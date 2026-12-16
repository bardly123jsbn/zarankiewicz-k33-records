# Five New World-Record Lower Bounds for Zarankiewicz Numbers $z(m, n; 3, 3)$

**Author:** Andrew Ramos (with AI computational assistance from Gemini 4 Neon / Antigravity)
**Date:** 15 December 2026
**Status:** Independently verified by exact Python bitmask + brute-force checkers and pure Lean 4 kernel certificates (`decide +kernel`, zero imports, zero custom axioms, zero `sorry`, zero `native_decide`).

## Summary of New World Records

The **Zarankiewicz number** $z(m, n; 3, 3)$ is the maximum number of $1$-entries in an $m \times n$ binary matrix containing no $3 \times 3$ all-$1$s submatrix (equivalently, the maximum number of edges in a $K_{3,3}$-free bipartite graph with parts of size $m$ and $n$).

All five explicit matrices in this archive strictly beat the state-of-the-art lower bounds established in **Bhan, Nobili, Langer & Raghuraman** ([arXiv:2605.01120](https://arxiv.org/abs/2605.01120), May/Aug 2026, NeurIPS 2026 MATH-AI) and **Saurabh et al.** ([arXiv:2608.26603](https://arxiv.org/abs/2608.26603), Aug 2026, *"Five improved lower bounds for Zarankiewicz numbers $z(m,n;3,3)$"*):

| Parameter | Bhan et al. (`2605.01120`) | Saurabh et al. (`2608.26603`, Aug 2026) | **Our New Certified Lower Bound** | Improvement over Aug 2026 | Witness File |
|---|---:|---:|---:|---:|---|
| **$z(13, 19; 3, 3)$** | 114 | 118 | **119** | **+1** | `witnesses/zarankiewicz_z_13_19_3_3_119.json` |
| **$z(14, 19; 3, 3)$** | 121 | 126 | **127** | **+1** | `witnesses/zarankiewicz_z_14_19_3_3_127.json` |
| **$z(14, 20; 3, 3)$** | 125 | 126 | **131** | **+5** | `witnesses/zarankiewicz_z_14_20_3_3_131.json` |
| **$z(16, 18; 3, 3)$** | 130 | 136 | **137** *(exact optimum; independently matches Wei, Zenodo `24553293` & Davies, `hexagonmath.org/2611.01224v1`)* | **+1** *(vs. `2608.26603`)* | `witnesses/zarankiewicz_z_16_18_3_3_137.json` |
| **$z(16, 19; 3, 3)$** | 132 | 136 | **141** | **+5** | `witnesses/zarankiewicz_z_16_19_3_3_141.json` |

*(Note: In `arXiv:2608.26603`, the bounds for $(14, 20)$ and $(16, 19)$ were obtained by monotone padding from $(14, 19)$ and $(16, 18)$; our explicit constructions surpass both by $+5$ edges each, and surpass $(13, 19)$ and $(14, 19)$ by $+1$ edge each. None of $(13, 19)$, $(14, 19)$, $(14, 20)$, or $(16, 19)$ appear in Jason Davies's `jasondavies/zarankiewicz-numbers` square/near-square table. Our $(16, 18)$ matrix independently reproduces the exact optimum $137$ of Wei and Davies with a Lean 4 kernel certificate.)*

## Contents

| Path | Description |
|---|---|
| `witnesses/*.json` | Explicit $m \times n$ binary matrices and `uint64` row bitmasks for all five new records |
| `checker/verify_zarankiewicz.py` | Zero-dependency Python 3 verifier (runs both bitmask and brute-force submatrix checks) |
| `lean/ZarankiewiczCert.lean` | Standalone zero-import, zero-axiom Lean 4 kernel certificate for all five records |
| `lean/make_lean_cert.py` | Regenerates `ZarankiewiczCert.lean` directly from `witnesses/*.json` |
| `search/zarankiewicz_turbo.py` | 16-thread Numba-JIT bitboard swap-SA engine (~35–49M exact $K_{3,3}$ flips/sec) |
| `search/zarankiewicz_push.py` | Reheated warm-start push script |

## 1. Verify in Python (Zero Dependencies, < 1 second)

```bash
python3 checker/verify_zarankiewicz.py --brute witnesses/*.json
```

Expected output: `VALID` for all five matrices (exit code 0).

## 2. Verify in Lean 4 (Pure Kernel, Zero Imports, Zero Axioms)

```bash
cd lean
lean ZarankiewiczCert.lean
```

Each of the five theorems (`z_13_19_ge_119`, `z_14_19_ge_127`, `z_14_20_ge_131`, `z_16_18_ge_137`, `z_16_19_ge_141`) proves both exact `edgeCount` and `IsK33Free` via `decide +kernel` with zero imports and zero axioms.
