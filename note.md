# Improved Lower Bounds for Rectangular Zarankiewicz Numbers $z(m, n; 3, 3)$ with Lean 4 Kernel Certificates

**Author:** Andrew Ramos
**Date:** 15 December 2026
**Repository:** [https://github.com/bardly123jsbn/zarankiewicz-k33-records](https://github.com/bardly123jsbn/zarankiewicz-k33-records)
**Licence:** CC-BY-4.0

> **Disclosure of AI Assistance.** The 16-thread Numba bitboard search engine, independent Python checkers, Lean 4 kernel certificate generator, literature verification, and draft of this note were produced with assistance from an AI research agent (Gemini 4 Neon / Antigravity), directed and reviewed by Andrew Ramos. No language-model output is trusted on its own: every matrix is independently verified by a zero-dependency brute-force Python checker and proved in the Lean 4 kernel (`decide +kernel`, zero imports, zero `sorry`, zero `native_decide`, standard axiom `[propext]` only).

---

## Abstract

The Zarankiewicz number $z(m, n; 3, 3)$ is the maximum number of $1$-entries in an $m \times n$ binary matrix containing no $3 \times 3$ all-$1$s submatrix (equivalently, the maximum number of edges in a $K_{3,3}$-free bipartite graph with parts of sizes $m$ and $n$). Building on the May/August 2026 lower-bound tables of Bhan, Nobili, Langer, and Raghuraman (`arXiv:2605.01120`) and the five improvements of Saurabh et al. (`arXiv:2608.26603`), we construct explicit $K_{3,3}$-free binary matrices establishing four new lower bounds for rectangular parameters not covered by the square/near-square exact determinations of Wei (`zenodo.24553293`) and Davies (`hexagonmath.org/2611.01224v1`):

$$z(13, 19; 3, 3) \ge 119, \qquad z(14, 19; 3, 3) \ge 127, \qquad z(14, 20; 3, 3) \ge 131, \qquad z(16, 19; 3, 3) \ge 141.$$

These improve the August 2026 bounds of `arXiv:2608.26603` by $+1$, $+1$, $+5$, and $+5$ edges respectively. We also provide an explicit Lean-certified $16 \times 18$ witness with $137$ ones, independently reproducing the exact optimum $z(16, 18; 3, 3) = 137$ of Wei and Davies. Every matrix is verified both by a standalone zero-dependency Python brute-force checker and by a standalone, zero-import Lean 4 kernel certificate.

---

## 1. Definitions and Background

For positive integers $m, n, s, t$, the **Zarankiewicz number** $z(m, n; s, t)$ denotes the maximum number of $1$-entries in an $m \times n$ matrix $M \in \{0, 1\}^{m \times n}$ such that there exist no $s$ distinct rows and $t$ distinct columns whose intersection is the all-$1$s $s \times t$ submatrix. Equivalently, $z(m, n; s, t) = \operatorname{ex}(K_{m,n}, K_{s,t})$ is the maximum number of edges in a $K_{s,t}$-free subgraph of the complete bipartite graph $K_{m,n}$.

For $s = t = 3$, a binary matrix $M \in \{0,1\}^{m \times n}$ is $K_{3,3}$-free if and only if for every triple of distinct rows $0 \le r_1 < r_2 < r_3 < m$, the number of columns $c \in \{0, \dots, n-1\}$ satisfying $M_{r_1,c} = M_{r_2,c} = M_{r_3,c} = 1$ is at most $2$.

Recent computational progress in 2026 has sharply tightened the $s = t = 3$ tables:
- **Bhan, Nobili, Langer, and Raghuraman** (`arXiv:2605.01120`, May/Aug 2026) used reinforced LLM evolutionary search to establish exact values $z(11,21;3,3)=116$, $z(11,22;3,3)=121$, $z(12,22;3,3)=132$ and improve 41 lower bounds.
- **Saurabh et al.** (`arXiv:2608.26603`, Aug 2026) improved five entries from `arXiv:2605.01120` via kicked-greedy local search and monotone padding: $z(13,19;3,3) \ge 118$, $z(14,19;3,3) \ge 126$, $z(16,18;3,3) \ge 136$, $z(14,20;3,3) \ge 126$, and $z(16,19;3,3) \ge 136$.
- **Wei** (`doi:10.5281/zenodo.24553293`) and **Jason Davies** (`hexagonmath.org/2611.01224v1`, `github.com/jasondavies/zarankiewicz-numbers`) settled exact square and near-square values through order $24$, including $z(16,18;3,3) = 137$.

---

## 2. Main Results

**Theorem (Computer-Assisted, Lean 4 Kernel-Certified).**
The following lower bounds hold for the Zarankiewicz numbers $z(m, n; 3, 3)$:

| Parameter | `arXiv:2605.01120` | `arXiv:2608.26603` | Prior Exact (`Wei`/`Davies`) | **This Work** | Gain vs. `2608.26603` | Row Degs | Col Degs |
|---|---:|---:|---:|---:|---:|---|---|
| $z(13, 19; 3, 3)$ | 114 | 118 | — | **119** | **+1** | 8–10 | 3–7 |
| $z(14, 19; 3, 3)$ | 121 | 126 | — | **127** | **+1** | 8–10 | 5–8 |
| $z(14, 20; 3, 3)$ | 125 | 126 | — | **131** | **+5** | 9–10 | 4–8 |
| $z(16, 18; 3, 3)$ | 130 | 136 | 137 | **137** | **+1** *(matches exact)* | 6–9 | 6–9 |
| $z(16, 19; 3, 3)$ | 132 | 136 | — | **141** | **+5** | 7–10 | 6–9 |

---

## 3. Search Methodology

Each row of an $m \times n$ binary matrix ($n \le 64$) is encoded as a single 64-bit unsigned integer (`uint64`). Define the violation energy
$$E(M) = \sum_{0 \le r_1 < r_2 < r_3 < m} \binom{\operatorname{popcount}(M_{r_1} \mathbin{\&} M_{r_2} \mathbin{\&} M_{r_3})}{3},$$
so $E(M) = 0$ if and only if $M$ is $K_{3,3}$-free.

Toggling a single bit $(r, c)$ only affects row triples $(r, i, j)$ where both rows $i$ and $j$ have bit $c$ set. Pre-collecting the active rows at column $c$ reduces each exact $\Delta E$ evaluation to roughly $15$–$35$ bitwise AND + SWAR popcount operations. Compiled with Numba-JIT (`@njit(parallel=True)`) across 16 CPU threads (AMD Ryzen 7 9800X3D), fixed-density swap simulated annealing (`search/zarankiewicz_turbo.py`) evaluates **35–49 million exact $K_{3,3}$ swaps per second**, finding all five certified witnesses in under 16 seconds total.

---

## 4. Independent & Formal Verification

1. **Zero-Dependency Python Verifier (`checker/verify_zarankiewicz.py --brute`):** Independently validates every JSON witness using both (a) exact bitmask row-triple checks and (b) explicit nested-loop enumeration of every row triple and column scan. All five matrices pass with exit code `0`.
2. **Standalone Lean 4 Kernel Certificates (`lean/ZarankiewiczCert.lean`):** With **zero external imports** (no Mathlib required), we define `IsK33Free` directly on `Fin m → Fin n → Bool`, prove the soundness theorem `isK33Free_of_checkR1` from first principles by induction, and certify all five theorems (`z_13_19_ge_119`, `z_14_19_ge_127`, `z_14_20_ge_131`, `z_16_18_ge_137`, `z_16_19_ge_141`) via `decide +kernel`. Lean 4.33.1 compiles the file with exit code `0`, zero warnings, and `#print axioms` reports `[propext]` only (no `sorryAx`, no `Lean.ofReduceBool` / `native_decide`).

---

## 5. Reproducibility & Integrity

All witness JSON files, verification scripts, search code, and Lean 4 certificates are archived at `https://github.com/bardly123jsbn/zarankiewicz-k33-records` with cryptographic checksums in `SHA256SUMS.txt`.
