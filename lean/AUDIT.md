# Kernel axiom audit

Lean reported dependencies for 14 distinct declarations in 14 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 12.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BilliardRigidity.ao_lem_ratios` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `BilliardRigidity.exists_horizontal_basis_of_stable` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BilliardRigidity.first_slot_radical_properties` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BilliardRigidity.fo_dichotomy_H_mem` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BilliardRigidity.fo_dichotomy_H_not_mem` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BilliardRigidity.fo_dichotomy_zero_mem` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BilliardRigidity.fo_dichotomy_zero_not_mem` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BilliardRigidity.fv_lem_compact` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BilliardRigidity.fv_lem_infdescent_filtered` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BilliardRigidity.nilpotent_of_trivial_adjoint_series` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `BilliardRigidity.prime_cycle_support_card_le` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `BilliardRigidity.pv_log_deriv_identity` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BilliardRigidity.trace_descent_of_deriv_mem` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BilliardRigidity.zeroSum_le_of_shift_invariant_nonconstant` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
