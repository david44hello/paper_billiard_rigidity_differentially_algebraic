# What to Read — `BilliardRigidity` (Lean 4.37.1)

This guide explains the module layout, proof architecture, compiled non-vacuous witnesses, automated checks, and exact scope boundaries of the Lean 4.37.1 formalization for *Birkhoff's Conjecture Holds for Smooth Convex Interior-Band Billiards with Differentially Algebraic Support Functions* (version 1, `doi:10.5281/zenodo.25770480`).

Theorem numbers as in version 1 of the paper.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## 1. Entry Points and Verification Files

- `BilliardRigidity/Defs.lean`: Every shared definition (`IsSubnormalIn`, `IsSubnormalOfDefect`, `cyclicJacobiCoeff`, `CyclicBracketData`, `SymPoly`, `SymPow`, `symLinear`, `evalAtFunctional`, `cyclicShift`, `constSubspace`, `zeroSumSubspace`, `primeCyclotomicPoly`, `rightNested`, `firstSlotRadical`) referenced by the 14 compared statements.
- `BilliardRigidityChallenge.lean`: Standalone open-proof declarations of all 14 compared theorems importing only `BilliardRigidity.Defs` and focused Mathlib modules. Never imports any proof module of `BilliardRigidity`.
- `BilliardRigiditySolution.lean`: Imports `BilliardRigidity` and supplies all 14 verified proofs. Never imports `BilliardRigidityChallenge`.
- `CLAIM_MAP.tsv`: Row-by-row correspondence across Sections 1–21 and Appendices A–J of version 1 of the paper (26 total rows: 14 mapped comparison rows + 12 explicitly documented unmapped analytic/geometric assembly rows).
- `PrintAxioms.lean` and `AUDIT.md`: Verified `#print axioms` output confirming all 14 compared declarations and all 3 compiled witnesses declare zero custom axioms and zero `sorry`.
- `scripts/check.sh`, `scripts/audit.py`, and `FROZEN_STATEMENTS_SHA256SUMS`: End-to-end checksum, source-scan, cold-build, and axiom-audit harness.

## 2. Module-by-Module Guide and Non-Vacuous Witnesses

1. **`BilliardRigidity/Defs.lean`**:
   - Shared definitions for subnormal chains, cyclic Fourier-bracket data, symmetric-algebra evaluation, cyclic shift subspaces, prime cyclotomic polynomials, right-nested Lie commutators, and the first-slot radical ideal.
2. **`BilliardRigidity/Dichotomy.lean`** (Section 6, Proposition 6.1):
   - Proves the `H ∉ E` Fourier averaging theorem (`fo_dichotomy_H_not_mem`), the `H ∈ E, 0 ∉ S` telescoping theorem (`fo_dichotomy_zero_not_mem`), the `H ∈ E, 0 ∈ S` real-linear separation and Jacobi dichotomy (`fo_dichotomy_zero_mem`), and the combined `H ∈ E` dichotomy (`fo_dichotomy_H_mem`).
3. **`BilliardRigidity/CompactSubnormal.lean`** (Section 10.2, Lemma 10.3 — formalized in full):
   - Proves unconditionally in any Hausdorff topological group that finitely many compact open subnormal subgroups together with any compact subgroup generate a compact subgroup (`fv_lem_compact`).
4. **`BilliardRigidity/DiffAlgebra.lean`** (Section 10.1, Lemma 10.2):
   - Proves horizontal basis existence for `D`-stable submodules (`exists_horizontal_basis_of_stable`), characteristic-zero algebraic trace descent (`trace_descent_of_deriv_mem`), the Picard–Vessiot logarithmic derivative identity (`pv_log_deriv_identity`), and filtered differential module descent (`fv_lem_infdescent_filtered`).
5. **`BilliardRigidity/NilpotentTurn.lean`** (Section 15, Proposition 15.2 & Section 17.3, Theorem 9.1):
   - Proves the prime-cycle support cardinality bound (`prime_cycle_support_card_le`), nilpotency from a finite ideal series with trivial quotient adjoint action (`nilpotent_of_trivial_adjoint_series`), cyclotomic shift irreducibility (`zeroSum_le_of_shift_invariant_nonconstant`), and first-slot radical ideal stability and pullback equality (`first_slot_radical_properties`).
6. **`BilliardRigidity/RationalGridCompactness.lean`**, **`RationalGridLocalRing.lean`**, **`TwoBlockDet.lean`**, and **`RationalGridRatios.lean`** (Section 21, Lemma 21.1 — formalized in full):
   - Prove unit-sphere compactness and factorial grid refinement (`exists_minimal_factorial_grid`), local ring structure of homogeneous ratios (`ratioSubring`, `IsLocalRing`, `exists_all_index_sums_of_ratioZ_mem`), two-block determinant algebraicity (`two_block_det_mem_complex`), unique simple root isolation and Nakayama's lemma (`ratioZ_mem_ratioSubring`), and the full unconditional impossibility theorem (`ao_lem_ratios`).
7. **`BilliardRigidity/Witnesses.lean`** (3 compiled non-vacuous witnesses):
   - `witness_fo_dichotomy_triple` (`q = 5`, three-frequency branch), `witness_fv_lem_compact` (`Equiv.Perm (Fin 3)` with `A₃`), and `witness_ao_lem_ratios_dim2` (`N = 2`, `RatFunc ℂ` linear functional and explicit bilinear family).

## 3. Automated Checks

- **Lean 4.37.1 (`bash scripts/check.sh`)**: verifies `FROZEN_STATEMENTS_SHA256SUMS`, scans all Lean sources via `scripts/audit.py --scan`, cold-builds `BilliardRigidity`, `BilliardRigiditySolution`, and `BilliardRigidityChallenge`, executes `PrintAxioms.lean`, and verifies `AUDIT.md` matches Lean's `#print axioms` output (zero custom axioms).
- **Comparator (`lake --no-cache comparator --config=comparator.json`)**: verifies that all 14 compared declarations in `BilliardRigiditySolution` match their standalone statements in `BilliardRigidityChallenge` and that no unpermitted axioms are used, including the bundled `nanoda` kernel check (`enable_nanoda: true`).
- **Standalone `nanoda` (`0.4.32`)**: independent external kernel check on the exported proof terms of `BilliardRigiditySolution`.

## 4. Honest Scope Boundaries

This is an honest **partial formalization** (`14` mapped comparison rows + `12` unmapped rows in `CLAIM_MAP.tsv`):
- **Formalized in full unconditionally**: Lemma 10.3 (`fv_lem_compact`) and Lemma 21.1 (`ao_lem_ratios`), plus the algebraic, differential-algebraic, and Lie-theoretic cores of Proposition 6.1, Lemma 10.2, Proposition 15.2, and Theorem 9.1 (Section 17.3).
- **Zero external axioms and zero conditional cited hypotheses**: all 14 compared declarations are proved unconditionally from Mathlib.
- **Outside comparison scope (12 unmapped rows in `CLAIM_MAP.tsv`)**: Analytic and geometric billiard-dynamics constructions of Theorem 1.1, Theorem 3.1, Proposition 4.1, Proposition 6.1 (geometric setup), Theorem 9.1 (formal variation algebra construction and finite-dimensionality), Theorem 10.1 and Lemma 10.4, Theorem 11.1, Corollary 12.1, Proposition 14.1, Proposition 15.2 (geometric assembly), Proposition 20.1 (with Lemmas 18.1, 18.2, and 19.1), and Appendices A–J (Theorem A.1, Propositions C.1, E.1, F.2, and Lemmas B.1, D.1, F.1, G.1, H.1).
