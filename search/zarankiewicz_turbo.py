"""
zarankiewicz_turbo.py: Ultra-fast 16-thread Numba-JIT bitboard Simulated Annealing /
Focused Tabu Search for shattering 2026 World Records on Zarankiewicz Numbers z(m, n; 3, 3)!

Exact mathematical problem:
  Find an m x n binary matrix M with maximum number of 1s such that NO 3 rows
  and 3 columns form an all-1s 3x3 submatrix (i.e. K_{3,3}-free bipartite graph).
  Equivalently: for every triple of distinct rows (r1, r2, r3),
      popcount(M[r1] & M[r2] & M[r3]) <= 2.

Key speed optimization:
  - Each row is a single uint64 bitmask (n <= 64).
  - Exact violation count E = sum_{r1<r2<r3} C(popcount(row[r1] & row[r2] & row[r3]), 3).
  - Incremental delta when flipping bit (r, c) only touches pairs (r1, r2) of other rows
    that BOTH have bit c set! That's only ~15-30 pairs instead of all C(m,3) triples!
  - Evaluates millions of exact K_{3,3} flips per second per thread!
  - Starts at target density K (strictly > current 2026 world record!) and drives E -> 0!
"""
import os
import sys
import json
import time
import math
import argparse
import numpy as np
from numba import njit, prange


@njit
def popcnt64(x):
    # Fast SWAR popcount for uint64 in Numba
    x = x - ((x >> np.uint64(1)) & np.uint64(0x5555555555555555))
    x = (x & np.uint64(0x3333333333333333)) + ((x >> np.uint64(2)) & np.uint64(0x3333333333333333))
    x = (x + (x >> np.uint64(4))) & np.uint64(0x0F0F0F0F0F0F0F0F)
    return int((x * np.uint64(0x0101010101010101)) >> np.uint64(56))


@njit
def comb3(k):
    if k < 3:
        return 0
    return k * (k - 1) * (k - 2) // 6


@njit
def total_k33(rows):
    m = len(rows)
    tot = 0
    for i in range(m - 2):
        ri = rows[i]
        for j in range(i + 1, m - 1):
            rij = ri & rows[j]
            if popcnt64(rij) < 3:
                continue
            for l in range(j + 1, m):
                c = popcnt64(rij & rows[l])
                if c >= 3:
                    tot += c * (c - 1) * (c - 2) // 6
    return tot


@njit
def delta_flip(rows, r, c):
    """Exact change in K_{3,3} count when toggling bit c in row r."""
    m = len(rows)
    bit = np.uint64(1) << np.uint64(c)
    was_one = (rows[r] & bit) != np.uint64(0)
    # Collect other rows that have bit c set!
    # (Only triples (r, i, j) where BOTH i and j have bit c set change their intersection size!)
    active = np.empty(m, dtype=np.int32)
    na = 0
    for i in range(m):
        if i != r and (rows[i] & bit) != np.uint64(0):
            active[na] = i
            na += 1
    if na < 2:
        return 0

    rr = rows[r]
    d = 0
    if was_one:
        # Removing bit c: intersection size decreases from k to k-1 => delta = -C(k-1, 2)
        for a in range(na - 1):
            ri = rows[active[a]]
            rri = rr & ri
            for b in range(a + 1, na):
                k = popcnt64(rri & rows[active[b]])
                if k >= 3:
                    d -= (k - 1) * (k - 2) // 2
    else:
        # Adding bit c: intersection size increases from k to k+1 => delta = +C(k, 2)
        for a in range(na - 1):
            ri = rows[active[a]]
            rri = rr & ri
            for b in range(a + 1, na):
                k = popcnt64(rri & rows[active[b]])
                if k >= 2:
                    d += k * (k - 1) // 2
    return d


@njit
def sa_worker_numba(m, n, target_ones, max_steps, seed):
    """
    Swap-based Simulated Annealing at fixed number of ones = `target_ones`!
    Moves: pick a random 1-cell (r1, c1) and a random 0-cell (r0, c0),
    swap them (keeping total ones = target_ones), and accept via Metropolis criterion!
    """
    np.random.seed(seed)
    rows = np.zeros(m, dtype=np.uint64)

    # Initialize with a balanced random matrix with `target_ones` ones
    # (roughly equal row degrees for low initial K_{3,3} energy!)
    base_d = target_ones // m
    rem = target_ones % m
    cols_idx = np.arange(n, dtype=np.int32)
    for r in range(m):
        deg = base_d + (1 if r < rem else 0)
        # Fisher-Yates partial shuffle
        for k in range(deg):
            j = k + np.random.randint(0, n - k)
            tmp = cols_idx[k]; cols_idx[k] = cols_idx[j]; cols_idx[j] = tmp
            rows[r] |= (np.uint64(1) << np.uint64(cols_idx[k]))

    energy = total_k33(rows)
    if energy == 0:
        return 0, rows.copy()

    best_e = energy
    best_rows = rows.copy()

    T_start = 4.0
    T_end = 0.08
    # Maintain lists of 1-cells and 0-cells? Easier: fast rejection sampling (density ~ 0.45-0.55 => ~2 tries!)
    for step in range(max_steps):
        if energy == 0:
            return 0, rows.copy()
        if (step & 1023) == 0:
            frac = step / max_steps
            T = T_start * ((T_end / T_start) ** frac)

        # Pick random 1-cell (r1, c1)
        r1 = np.random.randint(0, m)
        c1 = np.random.randint(0, n)
        while (rows[r1] & (np.uint64(1) << np.uint64(c1))) == np.uint64(0):
            r1 = np.random.randint(0, m)
            c1 = np.random.randint(0, n)

        # Pick random 0-cell (r0, c0) (50% chance same row r1 to keep row degrees balanced!)
        if np.random.random() < 0.5:
            r0 = r1
            c0 = np.random.randint(0, n)
            tries = 0
            while (rows[r0] & (np.uint64(1) << np.uint64(c0))) != np.uint64(0) and tries < 8:
                c0 = np.random.randint(0, n)
                tries += 1
            if (rows[r0] & (np.uint64(1) << np.uint64(c0))) != np.uint64(0):
                continue
        else:
            r0 = np.random.randint(0, m)
            c0 = np.random.randint(0, n)
            while (rows[r0] & (np.uint64(1) << np.uint64(c0))) != np.uint64(0):
                r0 = np.random.randint(0, m)
                c0 = np.random.randint(0, n)

        # Compute exact delta for removing (r1, c1) then adding (r0, c0)
        d1 = delta_flip(rows, r1, c1)
        rows[r1] ^= (np.uint64(1) << np.uint64(c1))
        d2 = delta_flip(rows, r0, c0)
        delta = d1 + d2

        if delta <= 0 or np.random.random() < math.exp(-delta / T):
            rows[r0] ^= (np.uint64(1) << np.uint64(c0))
            energy += delta
            if energy < best_e:
                best_e = energy
                best_rows = rows.copy()
                if best_e == 0:
                    return 0, best_rows
        else:
            # Revert (r1, c1)
            rows[r1] ^= (np.uint64(1) << np.uint64(c1))

    return best_e, best_rows


@njit(parallel=True)
def parallel_search(m, n, target_ones, max_steps, n_workers, base_seed):
    best_es = np.empty(n_workers, dtype=np.int64)
    all_rows = np.empty((n_workers, m), dtype=np.uint64)
    for w in prange(n_workers):
        e, r = sa_worker_numba(m, n, target_ones, max_steps, base_seed + w * 10007)
        best_es[w] = e
        all_rows[w] = r
    return best_es, all_rows


def exact_verify_k33_free(m, n, rows):
    """Independent 100% exact Python verification (no Numba!) of K_{3,3}-free matrix."""
    mat = [[int((int(rows[r]) >> c) & 1) for c in range(n)] for r in range(m)]
    ones = sum(sum(row) for row in mat)
    for r1 in range(m - 2):
        m1 = int(rows[r1])
        for r2 in range(r1 + 1, m - 1):
            m12 = m1 & int(rows[r2])
            if m12.bit_count() < 3:
                continue
            for r3 in range(r2 + 1, m):
                if (m12 & int(rows[r3])).bit_count() >= 3:
                    raise AssertionError(f"K33 found at rows ({r1},{r2},{r3})!")
    return ones, mat


def attack_cell(m, n, start_ones, steps=1_500_000, workers=16, seed=2026):
    print(f"\n================ ATTACKING z({m}, {n}; 3, 3) starting at {start_ones} ones ================", flush=True)
    cur = start_ones
    best_found = None
    while True:
        t0 = time.time()
        es, all_r = parallel_search(m, n, cur, steps, workers, seed + cur * 999)
        dt = time.time() - t0
        min_e = int(es.min())
        best_w = int(np.argmin(es))
        print(f"  target={cur}: min_K33={min_e} across {workers} threads ({dt:.2f}s, {workers*steps/dt/1e6:.1f}M flips/s)", flush=True)
        if min_e == 0:
            ones, mat = exact_verify_k33_free(m, n, all_r[best_w])
            assert ones == cur
            print(f"  !!! 100% CERTIFIED K_{{3,3}}-FREE ({m}x{n}) WITH {ones} ONES !!!", flush=True)
            out = rf"D:\lean-prover\search_workspace\zarankiewicz_z_{m}_{n}_3_3_{ones}.json"
            with open(out, "w") as f:
                json.dump({"m": m, "n": n, "s": 3, "t": 3, "ones": ones, "rows_uint64": [int(x) for x in all_r[best_w]], "matrix": mat}, f)
            best_found = (ones, out)
            cur += 1  # Keep pushing higher!!
        else:
            break
    return best_found


def main():
    # Warmup numba
    parallel_search(8, 8, 20, 100, 2, 1)

    # Targets from arXiv:2608.26603 (Aug 2026 records!):
    # z(14, 20; 3, 3) >= 126  -> attack 127, 128, 129, 130+!
    # z(16, 19; 3, 3) >= 136  -> attack 137, 138, 139, 140+!
    # z(13, 19; 3, 3) >= 118  -> attack 119+!
    # z(14, 19; 3, 3) >= 126  -> attack 127+!
    # z(16, 18; 3, 3) >= 136  -> attack 137+!
    targets = [
        (14, 20, 127),
        (16, 19, 137),
        (14, 19, 127),
        (16, 18, 137),
        (13, 19, 119),
    ]
    results = {}
    for m, n, start_k in targets:
        res = attack_cell(m, n, start_k, steps=1_500_000, workers=16, seed=2026)
        results[(m, n)] = res
    print("\n=== SUMMARY ===", results)


if __name__ == "__main__":
    main()
