<!-- LIVE-LINKS-START -->
**Lean 4 checked all proofs. Comparator matched all 14 compared declarations to their standalone Lean statements. nanoda checked the exported proof terms.**

**Partial formalization.** Of the 26 claim rows in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) (14 mapped comparison rows and 12 unmapped rows), this package proves Lemma 10.3 and Lemma 21.1 in full unconditionally and proves the core algebraic, differential-algebraic, and Lie-theoretic engines of Proposition 6.1, Lemma 10.2, Proposition 15.2, and Theorem 9.1 (Section 17.3), together with 3 concrete compiled non-vacuous witnesses. Several steps of this paper's own proof remain unformalized in the 12 unmapped rows—specifically the analytic and geometric billiard-dynamics constructions of Theorem 1.1, Theorem 3.1, Proposition 4.1, Proposition 6.1 (geometric setup), Theorem 9.1 (formal variation algebra construction and finite-dimensionality), Theorem 10.1 and Lemma 10.4, Theorem 11.1, Corollary 12.1, Proposition 14.1, Proposition 15.2 (geometric assembly), Proposition 20.1 (with Lemmas 18.1, 18.2, and 19.1), and Appendices A–J (Theorem A.1, Propositions C.1, E.1, F.2, and Lemmas B.1, D.1, F.1, G.1, H.1).

All 14 compared proofs (14 unconditional and 0 conditional) and all 3 compiled witnesses declare zero custom axioms and require no external hypotheses.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean verified all 14 compared proofs, 3 compiled witnesses, and supporting modules. | Passed |
| Comparator | All 14 compared declarations match their standalone Lean statements. | Passed |
| nanoda | Independent kernel checked the exported proof terms. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_billiard_rigidity_differentially_algebraic/
<!-- LIVE-LINKS-END -->

# Birkhoff Rigidity for Differentially Algebraic Support Functions (Lean 4)

Dave Goel · [Birkhoff's Conjecture Holds for Smooth Convex Interior-Band Billiards with Differentially Algebraic Support Functions](https://doi.org/10.5281/zenodo.25770480)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_billiard_rigidity_differentially_algebraic).

Theorem numbers as in version 1 of the paper.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

The [claim map](CLAIM_MAP.tsv) tracks all 26 rows across Sections 1–21 and Appendices A–J of version 1 of the paper (14 mapped comparison rows covering Proposition 6.1, Lemma 10.2, Lemma 10.3, Proposition 15.2, Theorem 9.1 / Section 17.3, and Lemma 21.1, and 12 unmapped rows recording the unformalized analytic, complex-analytic, Picard–Vessiot Galois, and geometric billiard-dynamics assembly steps).

## Formalized and compared results (14 unconditional declarations)

### Section 6 · Cyclic Fourier-bracket dichotomy (`BilliardRigidity/Dichotomy.lean`)

- **Proposition 6.1**:
  - `BilliardRigidity.fo_dichotomy_H_not_mem`: unconditional Fourier averaging over a prime cycle `ZMod q` when `H ∉ E`, forcing equality of all nonzero-index constants `c a`.
  - `BilliardRigidity.fo_dichotomy_zero_not_mem`: unconditional telescoping constancy when `H ∈ E` and `0 ∉ S`.
  - `BilliardRigidity.fo_dichotomy_zero_mem`: unconditional real-linear separation and Jacobi-identity dichotomy when `H ∈ E` and `0 ∈ S` (common-form branch vs three-frequency branch `{0, a, -a}`).
  - `BilliardRigidity.fo_dichotomy_H_mem`: unconditional combined `H ∈ E` dichotomy (Equations (6.2) and (6.3)).

### Section 10.1 · Differential-algebraic descent (`BilliardRigidity/DiffAlgebra.lean`)

- **Lemma 10.2**:
  - `BilliardRigidity.exists_horizontal_basis_of_stable`: unconditional existence of a horizontal `L`-basis for any `D`-stable submodule of `Fin n → L`.
  - `BilliardRigidity.trace_descent_of_deriv_mem`: unconditional characteristic-zero algebraic trace descent (`D_E a ∈ L` implies `a ∈ L` when `D_E`-constants lie in `L`).
  - `BilliardRigidity.pv_log_deriv_identity`: unconditional Picard–Vessiot logarithmic derivative identity `D(M⁻¹ δM) = M⁻¹ (δA) M` for commuting derivations `D, δ`.
  - `BilliardRigidity.fv_lem_infdescent_filtered`: unconditional filtered differential module descent over a finite horizontal-quotient filtration into an algebraic extension `E / L`.

### Section 10.2 · Compact open subnormal subgroups (`BilliardRigidity/CompactSubnormal.lean`)

- **Lemma 10.3 (formalized in full)**:
  - `BilliardRigidity.fv_lem_compact`: full unconditional proof that in any Hausdorff topological group, finitely many compact open subnormal subgroups together with one compact subgroup generate a compact subgroup.

### Sections 15 & 17.3 · Nilpotent Lie algebras and turn eigenvalues (`BilliardRigidity/NilpotentTurn.lean`)

- **Proposition 15.2**:
  - `BilliardRigidity.prime_cycle_support_card_le`: unconditional prime-cycle support cardinality bound `J.card ≤ a` from cyclic translates on `ZMod q`.
  - `BilliardRigidity.nilpotent_of_trivial_adjoint_series`: unconditional proof that a finite chain of Lie ideals with trivial adjoint action on successive quotients forces nilpotency (`lowerCentralSeries K L L m = ⊥` and `LieRing.IsNilpotent L`).
- **Theorem 9.1 (Section 17.3)**:
  - `BilliardRigidity.zeroSum_le_of_shift_invariant_nonconstant`: unconditional proof that irreducibility of `∑_{i < q} X^i` over `k` forces every shift-invariant subspace containing a nonconstant vector to contain the zero-sum hyperplane.
  - `BilliardRigidity.first_slot_radical_properties`: unconditional proof that for a nilpotent Lie algebra with `γ_{l+1} L = ⊥` and an automorphism eigenfunctional on `γ_l L`, the first-slot radical is a proper automorphism-stable ideal containing `[L, L]` whose pullbacks along surjective site projections coincide.

### Section 21 · Rational-grid profile impossibility (`BilliardRigidity/RationalGridCompactness.lean`, `RationalGridLocalRing.lean`, `TwoBlockDet.lean`, `RationalGridRatios.lean`)

- **Lemma 21.1 (formalized in full)**:
  - `BilliardRigidity.ao_lem_ratios`: full unconditional proof via unit-sphere compactness, factorial rational-grid refinement, the local ring of homogeneous ratios, two-block determinant algebraicity, unique simple root isolation, and Nakayama's lemma.

## Compiled non-vacuous witnesses (`BilliardRigidity/Witnesses.lean`)

- `BilliardRigidity.witness_fo_dichotomy_triple`: concrete `q = 5` three-frequency cyclic bracket data realizing `c 1 ≠ c 4` and `0 ∈ S` in Proposition 6.1.
- `BilliardRigidity.witness_fv_lem_compact`: concrete non-abelian topological group `Equiv.Perm (Fin 3)` with alternating subgroup `A₃` satisfying all hypotheses of Lemma 10.3.
- `BilliardRigidity.witness_ao_lem_ratios_dim2`: concrete `N = 2` rational-function model `F = RatFunc ℂ` with injective `ℂ`-linear functional `f` and explicit bilinear family `B` satisfying all hypotheses of Lemma 21.1.

## How to verify locally

From `lean/`:

```bash
bash scripts/check.sh
lake --no-cache comparator --config=comparator.json
```

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the module guide and [AUDIT.md](AUDIT.md) for the verified kernel axiom table.

## License

Copyright (C) Dave Goel 2026--now. All rights reserved. See [LICENSE](../LICENSE).
