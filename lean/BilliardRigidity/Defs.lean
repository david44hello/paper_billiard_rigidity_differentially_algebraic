-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

namespace BilliardRigidity

/-- `IsSubnormalIn H K d` states that the subgroup `H` is joined to `K` by a subnormal chain
`H = H₀ ◁ H₁ ◁ ⋯ ◁ H_r = K` of length `r ≤ d` (Section 10.2, Lemma 10.3). -/
inductive IsSubnormalIn {G : Type*} [Group G] : Subgroup G → Subgroup G → ℕ → Prop
  | refl (K : Subgroup G) (d : ℕ) : IsSubnormalIn K K d
  | step {H M K : Subgroup G} {d : ℕ} (hHM : H ≤ M) (hMK : M ≤ K)
      (hnorm : ∀ g ∈ K, ∀ m ∈ M, g * m * g⁻¹ ∈ M)
      (hsub : IsSubnormalIn H M d) : IsSubnormalIn H K (d + 1)

/-- `IsSubnormalOfDefect H d` states that `H` is subnormal in the ambient group `G` of defect
at most `d`. -/
def IsSubnormalOfDefect {G : Type*} [Group G] (H : Subgroup G) (d : ℕ) : Prop :=
  IsSubnormalIn H ⊤ d

/-- The coefficient of `X_{a+b+d}` in the Jacobi sum
`[X_a, [X_b, X_d]] + [X_b, [X_d, X_a]] + [X_d, [X_a, X_b]]`
for the cyclic Fourier bracket `[X_u, X_v] = (if u + v ∈ S then c u - c v else 0) X_{u+v}`
in Section 6 (Equation (6.4)). -/
def cyclicJacobiCoeff {q : ℕ} (S : Finset (ZMod q)) (c : ZMod q → ℂ) (a b d : ZMod q) : ℂ :=
  (if b + d ∈ S then (c b - c d) * (c a - c (b + d)) else 0) +
  (if d + a ∈ S then (c d - c a) * (c b - c (d + a)) else 0) +
  (if a + b ∈ S then (c a - c b) * (c d - c (a + b)) else 0)

/-- The cyclic Fourier-bracket data of Proposition 6.1 (case `H ∈ E`):
a prime cycle `ZMod q`, a symmetric frequency set `S = -S`, and coefficients `c : ZMod q → ℂ`
such that `a + b ∉ S → c a = c b` and the bracket `[X_a, X_b] = (c a - c b) X_{a+b}`
satisfies the Jacobi identity. -/
structure CyclicBracketData (q : ℕ) where
  S : Finset (ZMod q)
  c : ZMod q → ℂ
  symm : ∀ a ∈ S, -a ∈ S
  out_eq : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S → c a = c b
  jacobi : ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, a + b + d ∈ S → cyclicJacobiCoeff S c a b d = 0

/-- The symmetric algebra of a finite-dimensional complex space `V ≅ ℂ^N` modeled via
`MvPolynomial (Fin N) ℂ`, with its homogeneous degree-`m` subspace. -/
abbrev SymPoly (N : ℕ) := MvPolynomial (Fin N) ℂ

/-- The homogeneous degree-`m` component of `SymPoly N`, representing `Sym^m (ℂ^N)`. -/
abbrev SymPow (N m : ℕ) : Submodule ℂ (SymPoly N) :=
  MvPolynomial.homogeneousSubmodule (Fin N) ℂ m

/-- The linear embedding `ℂ^N →ₗ[ℂ] SymPoly N` sending `v` to `∑ i, v i • X i`. -/
noncomputable def symLinear (N : ℕ) : (Fin N → ℂ) →ₗ[ℂ] SymPoly N where
  toFun v := ∑ i : Fin N, MvPolynomial.C (v i) * MvPolynomial.X i
  map_add' u v := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, mul_assoc,
      ← Finset.mul_sum, MvPolynomial.smul_eq_C_mul]

/-- Evaluation of `SymPoly N` at a linear functional `f : (Fin N → ℂ) →ₗ[ℂ] F`,
sending `X i` to `f (Pi.single i 1)` and hence `symLinear N v` to `f v`. -/
noncomputable def evalAtFunctional {N : ℕ} {F : Type*} [CommSemiring F] [Algebra ℂ F]
    (f : (Fin N → ℂ) →ₗ[ℂ] F) : SymPoly N →ₐ[ℂ] F :=
  MvPolynomial.aeval (fun i : Fin N => f (Pi.single i 1))

lemma evalAtFunctional_symLinear {N : ℕ} {F : Type*} [CommSemiring F] [Algebra ℂ F]
    (f : (Fin N → ℂ) →ₗ[ℂ] F) (v : Fin N → ℂ) :
    evalAtFunctional f (symLinear N v) = f v := by
  unfold evalAtFunctional symLinear
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X]
  conv_rhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsingle : Pi.single i (v i) = v i • (Pi.single i (1 : ℂ) : Fin N → ℂ) := by
    ext j
    by_cases hij : j = i
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]
  rw [hsingle, map_smul, Algebra.smul_def]

lemma symLinear_mem_symPow {N : ℕ} (v : Fin N → ℂ) :
    symLinear N v ∈ SymPow N 1 := by
  change (symLinear N v).IsHomogeneous 1
  unfold symLinear
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (MvPolynomial.isHomogeneous_C (Fin N) (v i)).mul (MvPolynomial.isHomogeneous_X ℂ i)

/-- The cyclic shift operator `(cyclicShift k q v) j = v (j + 1)` on `ZMod q → k`. -/
def cyclicShift (k : Type*) [Semiring k] (q : ℕ) : (ZMod q → k) →ₗ[k] (ZMod q → k) where
  toFun v j := v (j + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The subspace of constant vectors in `ZMod q → k`. -/
def constSubspace (k : Type*) [Semiring k] (q : ℕ) : Submodule k (ZMod q → k) where
  carrier := {v | ∀ i j : ZMod q, v i = v j}
  add_mem' ha hb i j := by simp [ha i j, hb i j]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha i j := by simp [ha i j]

/-- The subspace of zero-sum vectors in `ZMod q → k`. -/
def zeroSumSubspace (k : Type*) [Semiring k] (q : ℕ) [NeZero q] : Submodule k (ZMod q → k) where
  carrier := {v | ∑ i : ZMod q, v i = 0}
  add_mem' {a b} ha hb := by
    change ∑ i : ZMod q, (a i + b i) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    change ∑ i : ZMod q, (c * a i) = 0
    rw [← Finset.mul_sum, ha, mul_zero]

/-- The `q`-th prime cyclotomic polynomial `∑_{i < q} X^i ∈ k[X]`. -/
noncomputable def primeCyclotomicPoly (k : Type*) [Semiring k] (q : ℕ) : Polynomial k :=
  ∑ i ∈ Finset.range q, Polynomial.X ^ i

/-- Right-nested Lie commutator `rightNested x = [x 0, [x 1, ... [x (l-1), x l] ...]]` of
`l + 1` elements of `L`. -/
def rightNested {L : Type*} [LieRing L] : ∀ {l : ℕ}, (Fin (l + 1) → L) → L
  | 0, x => x 0
  | _ + 1, x => ⁅x 0, rightNested (Fin.tail x)⁆

lemma rightNested_mem_lowerCentralSeries {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] :
    ∀ {l : ℕ} (x : Fin (l + 1) → L),
      rightNested x ∈ LieModule.lowerCentralSeries K L L l
  | 0, _ => by simp [rightNested]
  | l + 1, x => by
    rw [rightNested, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (x 0))
      (rightNested_mem_lowerCentralSeries (Fin.tail x))

lemma rightNested_map {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (f : L →ₗ⁅K⁆ L') :
    ∀ {l : ℕ} (x : Fin (l + 1) → L),
      f (rightNested x) = rightNested (f ∘ x)
  | 0, _ => rfl
  | l + 1, x => by
    simp only [rightNested, Function.comp_apply, LieHom.map_lie]
    rw [rightNested_map f (Fin.tail x)]
    rfl

lemma rightNested_head_add {L : Type*} [LieRing L] {l : ℕ} (x₁ x₂ : L) (y : Fin l → L) :
    rightNested (Fin.cons (x₁ + x₂) y) =
      rightNested (Fin.cons x₁ y) + rightNested (Fin.cons x₂ y) := by
  cases l with
  | zero => simp [rightNested]
  | succ l => simp [rightNested, add_lie]

lemma rightNested_head_smul {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {l : ℕ} (c : K) (x : L) (y : Fin l → L) :
    rightNested (Fin.cons (c • x) y) = c • rightNested (Fin.cons x y) := by
  cases l with
  | zero => simp [rightNested]
  | succ l => simp [rightNested, smul_lie]

/-- When `lowerCentralSeries K L L (l + 1) = ⊥`, inserting a commutator `[a, b]` into the first
slot of `rightNested` of length `l + 1` gives `0` (by Jacobi / centrality of `γ_l`). -/
lemma rightNested_head_lie_eq_zero {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {l : ℕ} (hlast : LieModule.lowerCentralSeries K L L (l + 1) = ⊥)
    (a b : L) (y : Fin l → L) :
    rightNested (Fin.cons ⁅a, b⁆ y) = 0 := by
  cases l with
  | zero =>
    have hmem : ⁅a, b⁆ ∈ LieModule.lowerCentralSeries K L L 1 := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (by simp)
    rw [hlast] at hmem
    simpa [rightNested] using hmem
  | succ l =>
    have hz : rightNested y ∈ LieModule.lowerCentralSeries K L L l :=
      rightNested_mem_lowerCentralSeries y
    have hbz : ⁅b, rightNested y⁆ ∈ LieModule.lowerCentralSeries K L L (l + 1) := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top b) hz
    have haz : ⁅a, rightNested y⁆ ∈ LieModule.lowerCentralSeries K L L (l + 1) := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) hz
    have h1 : ⁅a, ⁅b, rightNested y⁆⁆ = 0 := by
      have hmem : ⁅a, ⁅b, rightNested y⁆⁆ ∈ LieModule.lowerCentralSeries K L L (l + 2) := by
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) hbz
      rw [hlast] at hmem
      simpa using hmem
    have h2 : ⁅b, ⁅a, rightNested y⁆⁆ = 0 := by
      have hmem : ⁅b, ⁅a, rightNested y⁆⁆ ∈ LieModule.lowerCentralSeries K L L (l + 2) := by
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top b) haz
      rw [hlast] at hmem
      simpa using hmem
    change ⁅⁅a, b⁆, rightNested y⁆ = 0
    rw [lie_lie, h1, h2, sub_self]

/-- The first-slot radical ideal `b = {x ∈ L | ∀ y : Fin l → L, λ (rightNested (Fin.cons x y)) = 0}`
from Section 17.3 (proof of Theorem 9.1). -/
def firstSlotRadical {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {l : ℕ} (hlast : LieModule.lowerCentralSeries K L L (l + 1) = ⊥)
    (lam : L →ₗ[K] K) : LieIdeal K L where
  carrier := {x : L | ∀ y : Fin l → L, lam (rightNested (Fin.cons x y)) = 0}
  add_mem' {x₁ x₂} hx₁ hx₂ y := by
    rw [rightNested_head_add, map_add, hx₁ y, hx₂ y, add_zero]
  zero_mem' y := by
    have h0 : rightNested (Fin.cons (0 : L) y) = 0 := by
      cases l with
      | zero => rfl
      | succ l => simp [rightNested]
    rw [h0, map_zero]
  smul_mem' c x hx y := by
    rw [rightNested_head_smul, map_smul, hx y, smul_zero]
  lie_mem {a b} _ := by
    intro y
    rw [rightNested_head_lie_eq_zero hlast a b y, map_zero]

end BilliardRigidity
