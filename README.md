# Lean 4 Kernel-Certified $K_{3,3}$-Free Witnesses for Zarankiewicz Numbers $z(m, n; 3, 3)$

**Author:** Andrew Ramos (with AI computational assistance)
**Date:** 15 December 2026
**Status:** Independent Lean 4 kernel-certified constructions (`decide +kernel`, zero imports, zero custom axioms, zero `sorry`, zero `native_decide`, `[propext]` only). Ties the best known lower bound $z(14, 20; 3, 3) \ge 131$ and matches the exact optimum $z(16, 18; 3, 3) = 137$.

## Summary of Certified Witnesses

The **Zarankiewicz number** $z(m, n; 3, 3)$ is the maximum number of $1$-entries in an $m \times n$ binary matrix containing no $3 \times 3$ all-$1$s submatrix (equivalently, the maximum number of edges in a $K_{3,3}$-free bipartite graph with parts of size $m$ and $n$).

All five explicit matrices in this archive surpass the August 2026 arXiv lower bounds of **Bhan, Nobili, Langer & Raghuraman** ([arXiv:2605.01120](https://arxiv.org/abs/2605.01120)) and **Saurabh** ([arXiv:2608.26603](https://arxiv.org/abs/2608.26603)). Compared against the subsequent September–December 2026 public tables of **Norris** ([Zenodo 10.5281/zenodo.22985557](https://doi.org/10.5281/zenodo.22985557), Sep 2026) and **Amaro** ([joaoamaro70/zarankiewicz](https://github.com/joaoamaro70/zarankiewicz), Oct 2026), our constructions **tie the best known lower bound** at $(14, 20)$ ($131$), **match the exact optimum** at $(16, 18)$ ($137$), and fall $1$ short on $(13, 19)$, $(14, 19)$, and $(16, 19)$:

| Parameter | Bhan et al. (`2605.01120`) | Saurabh (`2608.26603`) | Norris (Sep 2026) / Amaro (Oct 2026) | **This Archive (Lean-Certified)** | Status vs. Dec 2026 Best | Witness File |
|---|---:|---:|---:|---:|---|---|
| **$z(13, 19; 3, 3)$** | 114 | 118 | **120** *(exact)* | **119** | $-1$ *(+1 vs. `2608.26603`)* | `witnesses/zarankiewicz_z_13_19_3_3_119.json` |
| **$z(14, 19; 3, 3)$** | 121 | 126 | **128** *(exact)* | **127** | $-1$ *(+1 vs. `2608.26603`)* | `witnesses/zarankiewicz_z_14_19_3_3_127.json` |
| **$z(14, 20; 3, 3)$** | 125 | 126 | **131** | **131** | **Ties best known** | `witnesses/zarankiewicz_z_14_20_3_3_131.json` |
| **$z(16, 18; 3, 3)$** | 130 | 136 | **137** *(exact)* | **137** | **Matches exact optimum** | `witnesses/zarankiewicz_z_16_18_3_3_137.json` |
| **$z(16, 19; 3, 3)$** | 132 | 136 | **142** *(upper 143)* | **141** | $-1$ *(+5 vs. `2608.26603`)* | `witnesses/zarankiewicz_z_16_19_3_3_141.json` |

*(Correction note: `v1.0.0` compared only against the August 2026 arXiv papers and mistakenly described these bounds as new records. `v1.0.1` corrects the record status to credit Norris (Sep 2026) and Amaro (Oct 2026), corrects "Saurabh et al." to single-author "Saurabh", and normalizes LF line endings in `SHA256SUMS.txt`.)*

## Contents

| Path | Description |
|---|---|
| `witnesses/*.json` | Explicit $m \times n$ binary matrices and `uint64` row bitmasks for all five certified constructions |
| `checker/verify_zarankiewicz.py` | Zero-dependency Python 3 verifier (runs both bitmask and brute-force submatrix checks) |
| `lean/ZarankiewiczCert.lean` | Standalone zero-import Lean 4 kernel certificate (`[propext]` only) for all five constructions |
| `lean/make_lean_cert.py` | Regenerates `ZarankiewiczCert.lean` directly from `witnesses/*.json` |
| `search/zarankiewicz_turbo.py` | 16-thread Numba-JIT bitboard swap-SA engine (~35–49M exact $K_{3,3}$ flips/sec) |
| `search/zarankiewicz_push.py` | Reheated warm-start push script |

## 1. Verify in Python (Zero Dependencies, < 1 second)

```bash
python3 checker/verify_zarankiewicz.py --brute witnesses/*.json
```

Expected output: `VALID` for all five matrices (exit code 0).

## 2. Verify in Lean 4 (Pure Kernel, Zero Imports, `[propext]` Only)

```bash
cd lean
lean ZarankiewiczCert.lean
```

Each of the five theorems (`z_13_19_ge_119`, `z_14_19_ge_127`, `z_14_20_ge_131`, `z_16_18_ge_137`, `z_16_19_ge_141`) proves both exact `edgeCount` and `IsK33Free` via `decide +kernel` with zero external imports and only the standard `[propext]` axiom.
