# BKK-Tight Tristability in a `(3, 8, 3)` Network and Minimal Four-State Dynamics in `(3, 7, 3)` Quadratic Zero-One Reaction Networks

**Author:** Ivan Besevic (ESIEE-IT, France — `ivan.besevic@edu.esiee-it.fr`, ORCID `0009-0004-4124-1465`)

## Overview

Tang and Zhang (August 2026, `arXiv:2608.01116`) completely classified multistability in minimal `(3, 6, 3)` quadratic zero-one reaction networks, proving that no `(3, 6, 3)` network admits more than **3** positive steady states despite the BKK upper bound of **5** for three-species quadratic zero-one systems.

This repository addresses the next two natural thresholds with small exact integer rate constants, radical-free rational univariate reductions, formal machine-checked proofs in **Lean 4.36.0** (12 top-level theorems, zero `sorry`, zero `native_decide`, standard axioms only — with Jacobian stability/instability defined directly on Mathlib's Fréchet derivative `fderiv` and full upper-bound completeness for both witness networks), independent homotopy-free certification in **Rust** (`pandsysroots` 0.34.0 + `pandroots` 0.31.0), and 250-decimal-place verification in **Python** (`mpmath`):

1. **BKK-Tight Tristability in `(3, 8, 3)`** (`CRNT.Tristable383.main_tristable_383`):
   - **8 reactions**, 3 species, stoichiometric rank 3, integer rate constants $\kappa = (6, 1, 7, 150, 219, 116, 225, 21)$:
     $$0 \xrightarrow{6} X_1,\quad X_1 \xrightarrow{1} X_1+X_2+X_3,\quad X_2 \xrightarrow{7} 0,\quad X_3 \xrightarrow{150} X_2,$$
     $$X_1+X_2 \xrightarrow{219} X_3,\quad X_1+X_2 \xrightarrow{116} X_2+X_3,\quad X_1+X_3 \xrightarrow{225} X_1,\quad X_2+X_3 \xrightarrow{21} X_1+X_2+X_3.$$
   - Admits **exact 5 nondegenerate positive steady states** (both existence and completeness proved in Lean 4, attaining the exact BKK upper bound of 5): **3 exponentially stable nodes** ($E_1, E_3, E_5$) and **2 unstable saddles** ($E_2, E_4$) with respect to Mathlib's `fderiv`.
   - **Complete end-to-end Lean 4 obstruction (`CRNT.Tristable383.no_four_pos_steady_states_sub7`)**: directly on the mass-action ODEs of the 7-reaction subnetwork `net383Sub7` obtained by dropping reaction 6 ($\kappa_6 = 0$), formally proves via an elementary Vieta lemma (`quintic_four_pos_roots_neg_c4_c2`) and `obstruction_k6_zero` that **no 4 pairwise-distinct positive steady states can exist for any strictly positive rate constants**.

2. **Minimal Four-State Dynamics in `(3, 7, 3)`** (`CRNT.FourStates373.main_four_states_373`):
   - **7 reactions** using all 7 distinct quadratic reactant complexes, stoichiometric rank 3, integer rate constants $\kappa = (724, 4959, 41, 17147, 9, 50, 55)$:
     $$0 \xrightarrow{724} X_1+X_2+X_3,\quad X_1 \xrightarrow{4959} X_2+X_3,\quad X_2 \xrightarrow{41} X_3,\quad X_3 \xrightarrow{17147} 0,$$
     $$X_1+X_2 \xrightarrow{9} 0,\quad X_1+X_3 \xrightarrow{50} X_1+X_2+X_3,\quad X_2+X_3 \xrightarrow{55} X_1+X_2+X_3.$$
   - Admits **exact 4 nondegenerate positive steady states** (both existence and completeness proved in Lean 4): **2 exponentially stable** ($E_1, E_3$) and **2 unstable** ($E_2, E_4$) with respect to Mathlib's `fderiv`. Combined with Tang & Zhang's `(3, 6, 3)` ceiling of 3, $m = 7$ is **proved minimal** for 4 positive steady states.

3. **BKK Mixed-Volume Barriers & Minimality Conjecture** (paper proof + open conjecture):
   - Proved on paper via exact Newton polytope volumes: omitting $0$ or any unimolecular reactant lowers the BKK bound from $5$ to $4$, while omitting any bimolecular reactant ($X_i + X_j$) lowers it to $3$ (a triangular prism of volume $1/2$). In particular, no `(3, 7, 3)` network with a repeated reactant complex can exceed 4 isolated complex steady states, and every `(3, m, 3)` network with $\ge 4$ steady states must include all 3 bimolecular reactants.
   - Motivated by these proved barriers, the all-parameter obstruction for `net383Sub7`, and heuristic (non-exhaustive in rate constants) numerical exploration over the 96,004 canonical 7-distinct-reactant `(3, 7, 3)` topologies, we conjecture that $m = 8$ is the minimum reaction count for 5 steady states and tristability in `(3, m, 3)` quadratic zero-one networks. (Exploratory search heuristics are kept outside this public verification repository; none of the proved results depends on them.)

## Repository Layout

- `lean/` — Formal Lean 4.36.0 + Mathlib `v4.36.0` proofs (`CRNT/Definitions.lean`, `CRNT/Tristable383.lean`, `CRNT/FourStates373.lean`, `CheckAxioms.lean`). Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- `rust-certifier/` — Standalone Rust binary using `pandsysroots 0.34.0` (no homotopy) and `pandroots 0.31.0` to independently certify both 3D polynomial systems and their reduced univariate polynomials.
- `verify_250dps.py` — Independent 250-decimal-place `mpmath` + exact `fractions.Fraction` verification script.
- `paper/` — Pure 7-bit ASCII AMS LaTeX manuscript (`crnt_zero_one_tristability.tex`) and compiled PDF (`crnt_zero_one_tristability.pdf`).
- `.github/workflows/ci.yml` — End-to-end CI verifying Lean 4, Rust, Python, and LaTeX PDF compilation.

## Reproducing All Checks

```bash
# 1. Lean 4.36.0 formal proofs + axiom audit
cd lean && lake exe cache get && lake build && lake env lean CheckAxioms.lean

# 2. Independent homotopy-free Rust certification (pandsysroots + pandroots)
cd ../rust-certifier && cargo run --release

# 3. 250-decimal-place mpmath + exact rational IVT verification
cd .. && python3 verify_250dps.py

# 4. Compile AMS LaTeX paper
cd paper && tectonic crnt_zero_one_tristability.tex
```
