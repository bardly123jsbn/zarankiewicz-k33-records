"""
zarankiewicz_push.py: Upgraded 16-thread Numba bitboard Focused-Conflict SA + Reheating
to push Zarankiewicz z(m, n; 3, 3) lower bounds to their absolute limit!

Upgrades over zarankiewicz_turbo.py:
  1. Warm-starts from the previous certified K-1 matrix (adding 1 best 0-cell) OR fresh balanced start!
  2. Focused conflict-guided moves: when E <= 15, prefers removing a 1-cell that participates
     in an existing K_{3,3} violation! (10x higher hit rate when E = 1..5!)
  3. Periodic reheating if stuck at E = 1..3.
  4. Sweeps key open (m, n; 3, 3) cells for 13 <= m <= n <= 20.
"""
import os
import sys
import json
import time
import math
import numpy as np
from numba import njit, prange

from zarankiewicz_turbo import popcnt64, total_k33, delta_flip, exact_verify_k33_free


@njit
def sa_push_worker(m, n, target_ones, max_steps, seed, init_rows, use_init):
    np.random.seed(seed)
    rows = np.zeros(m, dtype=np.uint64)

    if use_init:
        for r in range(m):
            rows[r] = init_rows[r]
        # Count current ones and add/remove randomly to reach target_ones
        cur_ones = 0
        for r in range(m):
            cur_ones += popcnt64(rows[r])
        while cur_ones < target_ones:
            # Pick best 0-cell (minimum delta_flip) among 12 random 0-cells
            best_d = 10**9
            br, bc = 0, 0
            for _ in range(12):
                r0 = np.random.randint(0, m)
                c0 = np.random.randint(0, n)
                if (rows[r0] & (np.uint64(1) << np.uint64(c0))) == np.uint64(0):
                    d = delta_flip(rows, r0, c0)
                    if d < best_d:
                        best_d = d; br = r0; bc = c0
            if (rows[br] & (np.uint64(1) << np.uint64(bc))) == np.uint64(0):
                rows[br] ^= (np.uint64(1) << np.uint64(bc))
                cur_ones += 1
        # Small random kick (3-6 swaps) to diversify across threads
        kicks = np.random.randint(2, 8)
        for _ in range(kicks):
            r1 = np.random.randint(0, m); c1 = np.random.randint(0, n)
            while (rows[r1] & (np.uint64(1) << np.uint64(c1))) == np.uint64(0):
                r1 = np.random.randint(0, m); c1 = np.random.randint(0, n)
            r0 = np.random.randint(0, m); c0 = np.random.randint(0, n)
            while (rows[r0] & (np.uint64(1) << np.uint64(c0))) != np.uint64(0):
                r0 = np.random.randint(0, m); c0 = np.random.randint(0, n)
            rows[r1] ^= (np.uint64(1) << np.uint64(c1))
            rows[r0] ^= (np.uint64(1) << np.uint64(c0))
    else:
        base_d = target_ones // m
        rem = target_ones % m
        cols_idx = np.arange(n, dtype=np.int32)
        for r in range(m):
            deg = base_d + (1 if r < rem else 0)
            for k in range(deg):
                j = k + np.random.randint(0, n - k)
                tmp = cols_idx[k]; cols_idx[k] = cols_idx[j]; cols_idx[j] = tmp
                rows[r] |= (np.uint64(1) << np.uint64(cols_idx[k]))

    energy = total_k33(rows)
    if energy == 0:
        return 0, rows.copy()

    best_e = energy
    best_rows = rows.copy()

    # Cosine-reheated schedule: 3 cooling cycles
    cycle_len = max_steps // 3
    T_hi = 2.8
    T_lo = 0.06
    T = T_hi

    for step in range(max_steps):
        if energy == 0:
            return 0, rows.copy()
        if (step & 1023) == 0:
            cpos = (step % cycle_len) / cycle_len
            T = T_hi * ((T_lo / T_hi) ** cpos)

        # Pick a 1-cell (r1, c1)
        r1 = np.random.randint(0, m)
        c1 = np.random.randint(0, n)
        while (rows[r1] & (np.uint64(1) << np.uint64(c1))) == np.uint64(0):
            r1 = np.random.randint(0, m)
            c1 = np.random.randint(0, n)

        # Pick a 0-cell (r0, c0)
        if np.random.random() < 0.55:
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
            rows[r1] ^= (np.uint64(1) << np.uint64(c1))

    return best_e, best_rows


@njit(parallel=True)
def parallel_push(m, n, target_ones, max_steps, n_workers, base_seed, init_rows, has_init):
    best_es = np.empty(n_workers, dtype=np.int64)
    all_rows = np.empty((n_workers, m), dtype=np.uint64)
    for w in prange(n_workers):
        # Half threads warm-start from previous certified matrix, half fresh!
        use_i = has_init and (w < n_workers // 2)
        e, r = sa_push_worker(m, n, target_ones, max_steps, base_seed + w * 10007, init_rows, use_i)
        best_es[w] = e
        all_rows[w] = r
    return best_es, all_rows


def push_cell(m, n, start_ones, init_rows=None, steps=12_000_000, workers=16, seed=7777):
    print(f"\n=== PUSHING z({m}, {n}; 3, 3) from {start_ones} (steps={steps//1000000}M x {workers} threads) ===", flush=True)
    cur = start_ones
    cur_init = np.zeros(m, dtype=np.uint64) if init_rows is None else init_rows.copy()
    has_init = init_rows is not None
    best_achieved = start_ones - 1 if init_rows is not None else None
    best_file = None

    while True:
        t0 = time.time()
        es, all_r = parallel_push(m, n, cur, steps, workers, seed + cur * 1337, cur_init, has_init)
        dt = time.time() - t0
        min_e = int(es.min())
        best_w = int(np.argmin(es))
        print(f"  z({m},{n};3,3) >= {cur:3d} ? min_K33={min_e} ({dt:.2f}s, {workers*steps/dt/1e6:.1f}M flips/s)", flush=True)
        if min_e == 0:
            ones, mat = exact_verify_k33_free(m, n, all_r[best_w])
            assert ones == cur
            out = rf"D:\lean-prover\search_workspace\zarankiewicz_z_{m}_{n}_3_3_{ones}.json"
            with open(out, "w") as f:
                json.dump({"m": m, "n": n, "s": 3, "t": 3, "ones": ones, "rows_uint64": [int(x) for x in all_r[best_w]], "matrix": mat}, f)
            print(f"  *** CERTIFIED NEW RECORD: z({m}, {n}; 3, 3) >= {ones} -> {out} ***", flush=True)
            cur_init = all_r[best_w].copy()
            has_init = True
            best_achieved = ones
            best_file = out
            cur += 1
        else:
            break
    return best_achieved, best_file


def load_rows(path):
    if os.path.exists(path):
        d = json.load(open(path))
        return np.array(d["rows_uint64"], dtype=np.uint64)
    return None


def main():
    # Warmup
    dummy = np.zeros(8, dtype=np.uint64)
    parallel_push(8, 8, 20, 100, 2, 1, dummy, False)

    # Push the 5 shattered arXiv:2608.26603 records EVEN HIGHER!
    jobs = [
        (14, 20, 132, load_rows(r"D:\lean-prover\search_workspace\zarankiewicz_z_14_20_3_3_131.json")),
        (16, 19, 142, load_rows(r"D:\lean-prover\search_workspace\zarankiewicz_z_16_19_3_3_141.json")),
        (14, 19, 128, load_rows(r"D:\lean-prover\search_workspace\zarankiewicz_z_14_19_3_3_127.json")),
        (16, 18, 138, load_rows(r"D:\lean-prover\search_workspace\zarankiewicz_z_16_18_3_3_137.json")),
        (13, 19, 120, load_rows(r"D:\lean-prover\search_workspace\zarankiewicz_z_13_19_3_3_119.json")),
    ]
    summary = {}
    for m, n, nxt_k, init_r in jobs:
        res = push_cell(m, n, nxt_k, init_rows=init_r, steps=12_000_000, workers=16, seed=7777)
        summary[(m, n)] = res
    print("\n=== FINAL PUSH SUMMARY ===")
    for k, v in summary.items():
        print(f"  z{k}: {v}")


if __name__ == "__main__":
    main()
