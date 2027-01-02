-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BilliardRigidity.Defs
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

namespace BilliardRigidity

/-- **Proposition 6.1 (Branch `H ∉ E`, Section 6):**
Let `q` be prime, `ζ : ℂ` a primitive `q`-th root of unity, `S : Finset (ZMod q)`, and
`c, D : ZMod q → ℂ`. If for every `j : ZMod q` and all nonzero `a, b ∈ S` we have
`D a * ζ ^ (-(j * a)).val - c a = D b * ζ ^ (-(j * b)).val - c b`, then `c a = c b` for all
nonzero `a, b ∈ S`. -/
theorem fo_dichotomy_H_not_mem {q : ℕ} [Fact q.Prime] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q)
    (S : Finset (ZMod q)) (c D : ZMod q → ℂ)
    (hagree : ∀ j : ZMod q, ∀ a ∈ S, a ≠ 0 → ∀ b ∈ S, b ≠ 0 →
      D a * ζ ^ (-(j * a)).val - c a = D b * ζ ^ (-(j * b)).val - c b) :
    ∀ a ∈ S, a ≠ 0 → ∀ b ∈ S, b ≠ 0 → c a = c b := by sorry

/-- **Proposition 6.1 (Branch `H ∈ E`, `0 ∉ S`, Section 6):**
For a prime `q` and cyclic Fourier-bracket data `B : CyclicBracketData q` with `0 ∉ B.S`,
all coefficients `B.c a` for `a ∈ B.S` are equal. -/
theorem fo_dichotomy_zero_not_mem {q : ℕ} [Fact q.Prime] (B : CyclicBracketData q)
    (h0 : (0 : ZMod q) ∉ B.S) :
    ∀ a ∈ B.S, ∀ b ∈ B.S, B.c a = B.c b := by sorry

/-- **Proposition 6.1 (Branch `H ∈ E`, `0 ∈ S`, Section 6):**
For a prime `q` and cyclic Fourier-bracket data `B : CyclicBracketData q` with `0 ∈ B.S`, either
all nonzero-index coefficients `B.c a` (`a ∈ B.S, a ≠ 0`) agree, or `B.S = {0, a, -a}` for some
nonzero `a : ZMod q` with opposite nonzero shifted coefficients `B.c a - B.c 0 = -(B.c (-a) - B.c 0) ≠ 0`. -/
theorem fo_dichotomy_zero_mem {q : ℕ} [Fact q.Prime] (B : CyclicBracketData q)
    (h0 : (0 : ZMod q) ∈ B.S) :
    (∀ a ∈ B.S, a ≠ 0 → ∀ b ∈ B.S, b ≠ 0 → B.c a = B.c b) ∨
    (∃ a : ZMod q, a ≠ 0 ∧ B.S = {0, a, -a} ∧
      B.c a - B.c 0 = -(B.c (-a) - B.c 0) ∧ B.c a - B.c 0 ≠ 0) := by sorry

/-- **Proposition 6.1 (Complete `H ∈ E` Dichotomy, Section 6):**
For a prime `q` and cyclic Fourier-bracket data `B : CyclicBracketData q`, either all
nonzero-index coefficients `B.c a` agree (Equation (6.2)), or `0 ∈ B.S` and `B.S = {0, a, -a}`
with `B.c a - B.c 0 = -(B.c (-a) - B.c 0) ≠ 0` (Equation (6.3)). -/
theorem fo_dichotomy_H_mem {q : ℕ} [Fact q.Prime] (B : CyclicBracketData q) :
    (∀ a ∈ B.S, a ≠ 0 → ∀ b ∈ B.S, b ≠ 0 → B.c a = B.c b) ∨
    (0 ∈ B.S ∧ ∃ a : ZMod q, a ≠ 0 ∧ B.S = {0, a, -a} ∧
      B.c a - B.c 0 = -(B.c (-a) - B.c 0) ∧ B.c a - B.c 0 ≠ 0) := by sorry

section HorizontalBasis

variable {L : Type*} [Field L]

/-- **Lemma 10.2 (Horizontal basis of a differential submodule, Section 10.1):**
For a field `L`, a derivation `D : Derivation ℤ L L`, and a `D`-stable `L`-submodule
`W ≤ (Fin n → L)`, there exist a pivot coordinate set `P : Finset (Fin n)` and an `L`-basis
`b : Module.Basis P L W` whose coordinate entries are all horizontal (`D ((b p).1 i) = 0`). -/
theorem exists_horizontal_basis_of_stable {n : ℕ} (D : Derivation ℤ L L)
    (W : Submodule L (Fin n → L))
    (hstable : ∀ w ∈ W, (fun i => D (w i)) ∈ W) :
    ∃ (P : Finset (Fin n)) (b : Module.Basis P L W),
      ∀ (p : P) (i : Fin n), D ((b p).1 i) = 0 := by sorry

end HorizontalBasis

section TraceDescent

variable {L E : Type*} [Field L] [Field E] [Algebra L E]

/-- **Lemma 10.2 (Characteristic-zero algebraic trace descent, Section 10.1):**
Let `E / L` be a field extension of characteristic zero with compatible derivations `D_L, D_E`
such that every `D_E`-constant of `E` lies in `L`. If `a ∈ E` is algebraic over `L` and
`D_E a ∈ L`, then `a ∈ L`. -/
theorem trace_descent_of_deriv_mem [CharZero L]
    (D_L : Derivation ℤ L L) (D_E : Derivation ℤ E E)
    (hcompat : ∀ x : L, D_E (algebraMap L E x) = algebraMap L E (D_L x))
    (hconst : ∀ x : E, D_E x = 0 → x ∈ Set.range (algebraMap L E))
    {a : E} (halg : IsAlgebraic L a)
    (hDa : D_E a ∈ Set.range (algebraMap L E)) :
    a ∈ Set.range (algebraMap L E) := by sorry

/-- **Lemma 10.2 (Picard–Vessiot logarithmic derivative identity, Section 10.1):**
Over any commutative ring `R` with commuting derivations `D, δ : Derivation ℤ R R`, if
`M, Minv, A : Matrix ι ι R` satisfy `Minv * M = 1`, `M * Minv = 1`, and `M.map D = A * M`,
then `(Minv * M.map δ).map D = Minv * A.map δ * M`. -/
theorem pv_log_deriv_identity {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D δ : Derivation ℤ R R) (hcomm : ∀ r : R, D (δ r) = δ (D r))
    (M Minv A : Matrix ι ι R)
    (hleft : Minv * M = 1) (hright : M * Minv = 1)
    (hsys : M.map D = A * M) :
    (Minv * M.map δ).map D = Minv * A.map δ * M := by sorry

/-- **Lemma 10.2 (Filtered differential module descent, Section 10.1):**
Let `E / L` be an algebraic field extension of characteristic zero with compatible derivations
`D_L, D_E` whose constants in `E` lie in `L`. If an `L`-module `M` carries an operator `ℒ` and
a finite filtration `⊥ = F 0 ≤ ⋯ ≤ F s = ⊤` whose successive quotients are spanned by elements
with `ℒ x ∈ F i`, then every `L`-linear map `φ : M →ₗ[L] E` intertwining `ℒ` with `D_E` lands
in `Set.range (algebraMap L E)`. -/
theorem fv_lem_infdescent_filtered [CharZero L]
    (D_L : Derivation ℤ L L) (D_E : Derivation ℤ E E)
    (hcompat : ∀ x : L, D_E (algebraMap L E x) = algebraMap L E (D_L x))
    (hconst : ∀ x : E, D_E x = 0 → x ∈ Set.range (algebraMap L E))
    (halg : Algebra.IsAlgebraic L E)
    {M : Type*} [AddCommGroup M] [Module L M]
    (ℒ : M → M)
    {s : ℕ} (F : Fin (s + 1) → Submodule L M)
    (hF0 : F 0 = ⊥)
    (hFs : F (Fin.last s) = ⊤)
    (hstep : ∀ i : Fin s,
      F i.succ ≤ F i.castSucc ⊔ Submodule.span L {x : M | x ∈ F i.succ ∧ ℒ x ∈ F i.castSucc})
    (φ : M →ₗ[L] E)
    (hintertwine : ∀ x : M, D_E (φ x) = φ (ℒ x)) :
    ∀ x : M, φ x ∈ Set.range (algebraMap L E) := by sorry

end TraceDescent

section Topological

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Lemma 10.3 (Section 10.2):**
In a Hausdorff topological group `G`, if `F` is a finite set of compact open subnormal subgroups
of `G` and `P` is a compact subgroup of `G`, then the subgroup `(⨆ H ∈ F, H) ⊔ P` generated by
all `H ∈ F` together with `P` is compact. -/
theorem fv_lem_compact [T2Space G] (F : Finset (Subgroup G)) (P : Subgroup G)
    (hF : ∀ H ∈ F, IsCompact (H : Set G) ∧ IsOpen (H : Set G) ∧ ∃ d : ℕ, IsSubnormalOfDefect H d)
    (hP : IsCompact (P : Set G)) :
    IsCompact (((⨆ H ∈ F, H) ⊔ P : Subgroup G) : Set G) := by sorry

end Topological

/-- **Proposition 15.2 (Prime-cycle support bound, Section 15):**
On a prime cycle `ZMod q`, if `J : Finset (ZMod q)` is nonempty and proper, and `ℱ` is a finite
family of subsets containing all cyclic translates `J.image (· + t)` with total cardinality
`∑ S ∈ ℱ, S.card ≤ q * a`, then `J.card ≤ a`. -/
theorem prime_cycle_support_card_le {q a : ℕ} [Fact q.Prime]
    (J : Finset (ZMod q)) (hne : J.Nonempty) (hprop : J ≠ Finset.univ)
    (ℱ : Finset (Finset (ZMod q)))
    (htrans : ∀ t : ZMod q, J.image (· + t) ∈ ℱ)
    (hsum : ∑ S ∈ ℱ, S.card ≤ q * a) :
    J.card ≤ a := by sorry

/-- **Proposition 15.2 (Nilpotency from trivial adjoint series, Section 15):**
If a Lie algebra `L` over a commutative ring `K` admits a chain of Lie ideals
`⊤ = I 0, ..., I m = ⊥` such that `⁅x, y⁆ ∈ I (k + 1)` whenever `y ∈ I k`, then
`lowerCentralSeries K L L m = ⊥` and `L` is nilpotent. -/
theorem nilpotent_of_trivial_adjoint_series {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {m : ℕ} (I : Fin (m + 1) → LieIdeal K L)
    (hI0 : I 0 = ⊤) (hIm : I (Fin.last m) = ⊥)
    (hstep : ∀ (k : Fin m) (x : L) (y : L), y ∈ I k.castSucc → ⁅x, y⁆ ∈ I k.succ) :
    LieModule.lowerCentralSeries K L L m = ⊥ ∧ LieRing.IsNilpotent L := by sorry

section CyclotomicShift

variable {k : Type*} [Field k]

/-- **Theorem 9.1 (Cyclotomic shift irreducibility, Section 17.3):**
Let `q` be prime and `k` a field over which `primeCyclotomicPoly k q = ∑_{i < q} X^i` is
irreducible. Any `cyclicShift k q`-invariant subspace `W ≤ (ZMod q → k)` containing a nonconstant
vector contains `zeroSumSubspace k q`. -/
theorem zeroSum_le_of_shift_invariant_nonconstant {q : ℕ} [Fact q.Prime]
    (hirr : Irreducible (primeCyclotomicPoly k q))
    (W : Submodule k (ZMod q → k))
    (hinv : ∀ v ∈ W, cyclicShift k q v ∈ W)
    {v : ZMod q → k} (hvW : v ∈ W) (hv_nonconst : v ∉ constSubspace k q) :
    zeroSumSubspace k q ≤ W := by sorry

end CyclotomicShift

section FirstSlotRadical

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- **Theorem 9.1 (First-slot radical ideal properties, Section 17.3):**
For a nilpotent Lie algebra `L` over a field `K` with `lowerCentralSeries K L L (l + 1) = ⊥`,
a Lie automorphism `A : L ≃ₗ⁅K⁆ L`, and a linear functional `lam : L →ₗ[K] K` satisfying
`lam (A z) = α * lam z` on `lowerCentralSeries K L L l` and nonzero on some `(l + 1)`-fold
right-nested commutator, `b := firstSlotRadical hlast lam` is a proper `A`-stable Lie ideal
containing all commutators `⁅a, b'⁆`, and for any family of surjective Lie homomorphisms
`π i : G →ₗ⁅K⁆ L` inducing identical `lam ∘ rightNested` values, all pullbacks `b.comap (π i)`
coincide. -/
theorem first_slot_radical_properties {l : ℕ}
    (hlast : LieModule.lowerCentralSeries K L L (l + 1) = ⊥)
    (A : L ≃ₗ⁅K⁆ L) (α : K)
    (lam : L →ₗ[K] K)
    (heigen : ∀ z ∈ LieModule.lowerCentralSeries K L L l, lam (A z) = α * lam z)
    (hnondeg : ∃ x : Fin (l + 1) → L, lam (rightNested x) ≠ 0) :
    let b := firstSlotRadical hlast lam
    b ≠ ⊤ ∧
    (∀ a b' : L, ⁅a, b'⁆ ∈ b) ∧
    (∀ x ∈ b, A x ∈ b) ∧
    (∀ {G : Type*} [LieRing G] [LieAlgebra K G] {ι : Type*}
      (π : ι → (G →ₗ⁅K⁆ L)),
      (∀ i, Function.Surjective (π i)) →
      (∀ (i j : ι) (g : Fin (l + 1) → G),
        lam (rightNested (fun r => π i (g r))) = lam (rightNested (fun r => π j (g r)))) →
      ∀ i j : ι, b.comap (π i) = b.comap (π j)) := by sorry

end FirstSlotRadical

/-- **Lemma 21.1 (Section 21):**
Let `F` be a field extension of `ℂ`, let `f : (Fin N → ℂ) →ₗ[ℂ] F` be an injective `ℂ`-linear
map, and let `B m hm l : SymPoly N →ₗ[ℂ] ((Fin N → ℂ) →ₗ[ℂ] ℂ)` (`m ≥ 1, l ∈ ℤ`) satisfy the
profile test: for every homogeneous `P ∈ SymPow N m` and every nonzero `w : Fin N → ℂ`, if
`B m hm l P w = 0` for all `l : ℤ`, then `evalAtFunctional f P = 0`.
Then there exist no families of nonzero vectors `x : ℚ → (Fin N → ℂ)` and
`u : (m : ℕ) → 1 ≤ m → ℚ → (Fin N → ℂ)` satisfying
`B m hm l (∏ i : Fin m, symLinear N (x (k i))) (u m hm (l + ∑ i, k i)) = 0`
for all `m ≥ 1`, `l : ℤ`, and `k : Fin m → ℚ`. -/
theorem ao_lem_ratios {N : ℕ} {F : Type*} [Field F] [Algebra ℂ F]
    (f : (Fin N → ℂ) →ₗ[ℂ] F) (hf : ∀ v : Fin N → ℂ, v ≠ 0 → f v ≠ 0)
    (B : (m : ℕ) → 1 ≤ m → ℤ → SymPoly N →ₗ[ℂ] ((Fin N → ℂ) →ₗ[ℂ] ℂ))
    (hprofile : ∀ (m : ℕ) (hm : 1 ≤ m) (P : SymPoly N) (_ : P ∈ SymPow N m) (w : Fin N → ℂ),
      w ≠ 0 → (∀ l : ℤ, B m hm l P w = 0) → evalAtFunctional f P = 0) :
    ¬ ∃ (x : ℚ → (Fin N → ℂ)) (u : (m : ℕ) → 1 ≤ m → ℚ → (Fin N → ℂ)),
      (∀ k : ℚ, x k ≠ 0) ∧
      (∀ (m : ℕ) (hm : 1 ≤ m) (j : ℚ), u m hm j ≠ 0) ∧
      (∀ (m : ℕ) (hm : 1 ≤ m) (l : ℤ) (k : Fin m → ℚ),
        B m hm l (∏ i : Fin m, symLinear N (x (k i)))
          (u m hm ((l : ℚ) + ∑ i : Fin m, k i)) = 0) := by sorry

end BilliardRigidity
