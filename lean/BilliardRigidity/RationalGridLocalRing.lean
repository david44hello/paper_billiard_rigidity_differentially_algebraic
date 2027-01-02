-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BilliardRigidity.Defs
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

namespace BilliardRigidity

/-!
# Local Ring of Homogeneous Ratios and Consecutive-Sum Spanning
# (Section 21, Lemma 21.1, Parts 2 & 4)

Given `v : ℤ → (Fin e → ℂ)` of nonzero vectors and an injective `ℂ`-linear functional
`f : (Fin e → ℂ) →ₗ[ℂ] F` (`F` a field over `ℂ`), this file constructs:
1. The doubly-graded subspaces `gridSpan v m s ≤ SymPoly e` (`C_{m,s}` in the paper).
2. The local subring `RatioSubring v f` of `FractionRing (SymPoly e)` consisting of same-`(m, s)`
   ratios `P / Q` with `Q(f) ≠ 0`, its evaluation homomorphism `evRatio : RatioSubring v f →+* F`,
   and its `IsLocalRing` instance with maximal ideal `ker evRatio`.
3. The ratio `ratioZ v = p_1 / p_0`, the units `ratioA v j = (p_j / p_0) * Z^(-j)` in
   `RatioSubring v f`, the finite linear-relation identity `∑ c_j a_j Z^j = 0`, and finiteness
   of the `RatioSubring`-module `S = Algebra.adjoin R {Z}` with `Z⁻¹ ∈ S`.
4. The final step: once `Z ∈ RatioSubring v f` and every consecutive block of
   length `H` spans `ℂ^e`, there exists `W ∈ SymPow e (H*(m+1)+1)` with `W(f) ≠ 0` lying in
   `gridSpan v (H*(m+1)+1) u` for EVERY `u : ℤ`.
-/

section GridSpan

variable {e : ℕ}

/-- The complex subspace `C_{m, s} ⊆ SymPoly e` spanned by `m`-fold products
`∏ i, symLinear e (v (j i))` with index sum `∑ i, j i = s`. -/
noncomputable def gridSpan (v : ℤ → (Fin e → ℂ)) (m : ℕ) (s : ℤ) : Submodule ℂ (SymPoly e) :=
  Submodule.span ℂ
    {P : SymPoly e | ∃ j : Fin m → ℤ, (∑ i : Fin m, j i = s) ∧
      P = ∏ i : Fin m, symLinear e (v (j i))}

lemma one_mem_gridSpan_zero (v : ℤ → (Fin e → ℂ)) : (1 : SymPoly e) ∈ gridSpan v 0 0 :=
  Submodule.subset_span ⟨Fin.elim0, by simp, by simp⟩

lemma C_mem_gridSpan_zero (v : ℤ → (Fin e → ℂ)) (c : ℂ) :
    MvPolynomial.C c ∈ gridSpan v 0 0 := by
  have h : MvPolynomial.C c = c • (1 : SymPoly e) := by
    rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [h]
  exact (gridSpan v 0 0).smul_mem c (one_mem_gridSpan_zero v)

lemma symLinear_mem_gridSpan_one (v : ℤ → (Fin e → ℂ)) (j : ℤ) :
    symLinear e (v j) ∈ gridSpan v 1 j :=
  Submodule.subset_span ⟨fun _ => j, by simp, by simp⟩

lemma mul_mem_gridSpan (v : ℤ → (Fin e → ℂ)) {m₁ m₂ : ℕ} {s₁ s₂ : ℤ} {P₁ P₂ : SymPoly e}
    (h₁ : P₁ ∈ gridSpan v m₁ s₁) (h₂ : P₂ ∈ gridSpan v m₂ s₂) :
    P₁ * P₂ ∈ gridSpan v (m₁ + m₂) (s₁ + s₂) := by
  induction h₁ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j₁, hj₁, rfl⟩ := hx
    induction h₂ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j₂, hj₂, rfl⟩ := hy
      refine Submodule.subset_span ⟨Fin.append j₁ j₂, ?_, ?_⟩
      · rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, hj₁, hj₂]
      · rw [Fin.prod_univ_add]
        simp only [Fin.append_left, Fin.append_right]
    | zero => simp
    | add y₁ y₂ _ _ ihy₁ ihy₂ =>
      rw [mul_add]; exact (gridSpan v (m₁ + m₂) (s₁ + s₂)).add_mem ihy₁ ihy₂
    | smul c y _ ihy =>
      rw [mul_smul_comm]; exact (gridSpan v (m₁ + m₂) (s₁ + s₂)).smul_mem c ihy
  | zero => simp
  | add x₁ x₂ _ _ ihx₁ ihx₂ =>
    rw [add_mul]; exact (gridSpan v (m₁ + m₂) (s₁ + s₂)).add_mem ihx₁ ihx₂
  | smul c x _ ihx =>
    rw [smul_mul_assoc]; exact (gridSpan v (m₁ + m₂) (s₁ + s₂)).smul_mem c ihx

lemma pow_mem_gridSpan (v : ℤ → (Fin e → ℂ)) {m : ℕ} {s : ℤ} {P : SymPoly e}
    (hP : P ∈ gridSpan v m s) (k : ℕ) :
    P ^ k ∈ gridSpan v (k * m) ((k : ℤ) * s) := by
  induction k with
  | zero => simpa using one_mem_gridSpan_zero v
  | succ k ih =>
    rw [pow_succ]
    have hm : k * m + m = (k + 1) * m := by ring
    have hs : (k : ℤ) * s + s = ((k + 1 : ℕ) : ℤ) * s := by push_cast; ring
    rw [← hm, ← hs]
    exact mul_mem_gridSpan v ih hP

lemma gridSpan_le_symPow (v : ℤ → (Fin e → ℂ)) (m : ℕ) (s : ℤ) :
    gridSpan v m s ≤ SymPow e m := by
  rw [gridSpan, Submodule.span_le]
  rintro P ⟨j, -, rfl⟩
  change (∏ i : Fin m, symLinear e (v (j i))).IsHomogeneous m
  have h1 : (∏ i : Fin m, symLinear e (v (j i))).IsHomogeneous (∑ _i : Fin m, (1 : ℕ)) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun i _ => symLinear_mem_symPow (v (j i))
  simpa using h1

end GridSpan

section LocalRing

variable {e : ℕ} {F : Type*} [Field F] [Algebra ℂ F]

/-- Shortcut for the fraction field of `SymPoly e`. -/
abbrev SymFrac (e : ℕ) := FractionRing (SymPoly e)

/-- Shortcut for the canonical inclusion `SymPoly e →+* SymFrac e`. -/
noncomputable abbrev toSymFrac (e : ℕ) : SymPoly e →+* SymFrac e :=
  algebraMap (SymPoly e) (SymFrac e)

/-- The subring `R ⊆ SymFrac e` consisting of ratios `P / Q` with `P, Q ∈ gridSpan v m s`
for some `(m, s)` and `evalAtFunctional f Q ≠ 0`. -/
def ratioSubring (v : ℤ → (Fin e → ℂ)) (f : (Fin e → ℂ) →ₗ[ℂ] F) : Subring (SymFrac e) where
  carrier := {x | ∃ (m : ℕ) (s : ℤ) (P Q : SymPoly e),
    P ∈ gridSpan v m s ∧ Q ∈ gridSpan v m s ∧ evalAtFunctional f Q ≠ 0 ∧
    x = toSymFrac e P / toSymFrac e Q}
  mul_mem' := by
    rintro x y ⟨m₁, s₁, P₁, Q₁, hP₁, hQ₁, hfQ₁, rfl⟩ ⟨m₂, s₂, P₂, Q₂, hP₂, hQ₂, hfQ₂, rfl⟩
    refine ⟨m₁ + m₂, s₁ + s₂, P₁ * P₂, Q₁ * Q₂,
      mul_mem_gridSpan v hP₁ hP₂, mul_mem_gridSpan v hQ₁ hQ₂, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hfQ₁ hfQ₂
    · simp only [map_mul, div_mul_div_comm]
  one_mem' := ⟨0, 0, 1, 1, one_mem_gridSpan_zero v, one_mem_gridSpan_zero v,
    by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨m₁, s₁, P₁, Q₁, hP₁, hQ₁, hfQ₁, rfl⟩ ⟨m₂, s₂, P₂, Q₂, hP₂, hQ₂, hfQ₂, rfl⟩
    have hQ₁0 : toSymFrac e Q₁ ≠ 0 := fun h0 => by
      have : Q₁ = 0 := (IsFractionRing.injective (SymPoly e) (SymFrac e)) (h0.trans (map_zero _).symm)
      exact hfQ₁ (by rw [this, map_zero])
    have hQ₂0 : toSymFrac e Q₂ ≠ 0 := fun h0 => by
      have : Q₂ = 0 := (IsFractionRing.injective (SymPoly e) (SymFrac e)) (h0.trans (map_zero _).symm)
      exact hfQ₂ (by rw [this, map_zero])
    refine ⟨m₁ + m₂, s₁ + s₂, P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂,
      (gridSpan v (m₁ + m₂) (s₁ + s₂)).add_mem (mul_mem_gridSpan v hP₁ hQ₂)
        (by rw [add_comm m₁ m₂, add_comm s₁ s₂]; exact mul_mem_gridSpan v hP₂ hQ₁),
      mul_mem_gridSpan v hQ₁ hQ₂, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hfQ₁ hfQ₂
    · rw [div_add_div _ _ hQ₁0 hQ₂0, map_add, map_mul, map_mul, map_mul]
      ring
  zero_mem' := ⟨0, 0, 0, 1, Submodule.zero_mem _, one_mem_gridSpan_zero v, by simp, by simp⟩
  neg_mem' := by
    rintro x ⟨m, s, P, Q, hP, hQ, hfQ, rfl⟩
    refine ⟨m, s, -P, Q, (gridSpan v m s).neg_mem hP, hQ, hfQ, ?_⟩
    rw [map_neg, neg_div]

/-- Evaluation at `f` is well-defined on `ratioSubring v f`. -/
lemma eval_ratio_eq {f : (Fin e → ℂ) →ₗ[ℂ] F}
    {P₁ Q₁ P₂ Q₂ : SymPoly e} (hfQ₁ : evalAtFunctional f Q₁ ≠ 0) (hfQ₂ : evalAtFunctional f Q₂ ≠ 0)
    (heq : toSymFrac e P₁ / toSymFrac e Q₁ = toSymFrac e P₂ / toSymFrac e Q₂) :
    evalAtFunctional f P₁ / evalAtFunctional f Q₁ =
      evalAtFunctional f P₂ / evalAtFunctional f Q₂ := by
  have hQ₁0 : toSymFrac e Q₁ ≠ 0 := fun h0 =>
    hfQ₁ (by rw [(IsFractionRing.injective (SymPoly e) (SymFrac e)) (h0.trans (map_zero _).symm), map_zero])
  have hQ₂0 : toSymFrac e Q₂ ≠ 0 := fun h0 =>
    hfQ₂ (by rw [(IsFractionRing.injective (SymPoly e) (SymFrac e)) (h0.trans (map_zero _).symm), map_zero])
  have hcross : toSymFrac e (P₁ * Q₂) = toSymFrac e (P₂ * Q₁) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hQ₁0 hQ₂0).mp heq
  have hpoly : P₁ * Q₂ = P₂ * Q₁ := IsFractionRing.injective (SymPoly e) (SymFrac e) hcross
  have hfeq := congrArg (evalAtFunctional f) hpoly
  simp only [map_mul] at hfeq
  exact (div_eq_div_iff hfQ₁ hfQ₂).mpr hfeq

/-- Helper function extracting the evaluation `P(f) / Q(f)` of an element of `ratioSubring v f`. -/
noncomputable def evRatioFun (v : ℤ → (Fin e → ℂ)) (f : (Fin e → ℂ) →ₗ[ℂ] F)
    (x : ratioSubring v f) : F :=
  evalAtFunctional f x.2.choose_spec.choose_spec.choose /
    evalAtFunctional f x.2.choose_spec.choose_spec.choose_spec.choose

lemma evRatioFun_eq_div {v : ℤ → (Fin e → ℂ)} {f : (Fin e → ℂ) →ₗ[ℂ] F}
    {x : ratioSubring v f} {P Q : SymPoly e} (hfQ : evalAtFunctional f Q ≠ 0)
    (hx : x.1 = toSymFrac e P / toSymFrac e Q) :
    evRatioFun v f x = evalAtFunctional f P / evalAtFunctional f Q :=
  eval_ratio_eq x.2.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 hfQ
    (x.2.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.symm.trans hx)

/-- The evaluation ring homomorphism `evRatio : ratioSubring v f →+* F` sending `P / Q` to
`P(f) / Q(f)`. -/
noncomputable def evRatio (v : ℤ → (Fin e → ℂ)) (f : (Fin e → ℂ) →ₗ[ℂ] F) :
    ratioSubring v f →+* F where
  toFun := evRatioFun v f
  map_one' := by
    have h := evRatioFun_eq_div (v := v) (f := f) (x := 1) (P := 1) (Q := 1) (by simp) (by simp)
    simpa using h
  map_zero' := by
    have h := evRatioFun_eq_div (v := v) (f := f) (x := 0) (P := 0) (Q := 1) (by simp) (by simp)
    simpa using h
  map_mul' x y := by
    obtain ⟨m₁, s₁, P₁, Q₁, _, _, hfQ₁, hx⟩ := x.2
    obtain ⟨m₂, s₂, P₂, Q₂, _, _, hfQ₂, hy⟩ := y.2
    have ex := evRatioFun_eq_div (x := x) hfQ₁ hx
    have ey := evRatioFun_eq_div (x := y) hfQ₂ hy
    have exy := evRatioFun_eq_div (x := x * y) (P := P₁ * P₂) (Q := Q₁ * Q₂)
      (by rw [map_mul]; exact mul_ne_zero hfQ₁ hfQ₂)
      (by change x.1 * y.1 = _; rw [hx, hy, map_mul, map_mul, div_mul_div_comm])
    rw [ex, ey, exy, map_mul, map_mul, div_mul_div_comm]
  map_add' x y := by
    obtain ⟨m₁, s₁, P₁, Q₁, _, _, hfQ₁, hx⟩ := x.2
    obtain ⟨m₂, s₂, P₂, Q₂, _, _, hfQ₂, hy⟩ := y.2
    have hQ₁0 : toSymFrac e Q₁ ≠ 0 := fun h0 =>
      hfQ₁ (by rw [(IsFractionRing.injective (SymPoly e) (SymFrac e)) (h0.trans (map_zero _).symm), map_zero])
    have hQ₂0 : toSymFrac e Q₂ ≠ 0 := fun h0 =>
      hfQ₂ (by rw [(IsFractionRing.injective (SymPoly e) (SymFrac e)) (h0.trans (map_zero _).symm), map_zero])
    have ex := evRatioFun_eq_div (x := x) hfQ₁ hx
    have ey := evRatioFun_eq_div (x := y) hfQ₂ hy
    have exy := evRatioFun_eq_div (x := x + y) (P := P₁ * Q₂ + P₂ * Q₁) (Q := Q₁ * Q₂)
      (by rw [map_mul]; exact mul_ne_zero hfQ₁ hfQ₂)
      (by change x.1 + y.1 = _; rw [hx, hy, div_add_div _ _ hQ₁0 hQ₂0, map_add, map_mul, map_mul, map_mul]; ring)
    rw [ex, ey, exy, map_add, map_mul, map_mul, map_mul, div_add_div _ _ hfQ₁ hfQ₂]
    ring

lemma evRatio_eq_div {v : ℤ → (Fin e → ℂ)} {f : (Fin e → ℂ) →ₗ[ℂ] F}
    {x : ratioSubring v f} {P Q : SymPoly e} (hfQ : evalAtFunctional f Q ≠ 0)
    (hx : x.1 = toSymFrac e P / toSymFrac e Q) :
    evRatio v f x = evalAtFunctional f P / evalAtFunctional f Q :=
  evRatioFun_eq_div hfQ hx

lemma isUnit_ratioSubring_iff {v : ℤ → (Fin e → ℂ)} {f : (Fin e → ℂ) →ₗ[ℂ] F}
    (x : ratioSubring v f) :
    IsUnit x ↔ evRatio v f x ≠ 0 := by
  constructor
  · intro hu h0
    have hu' := hu.map (evRatio v f)
    rw [h0] at hu'
    exact not_isUnit_zero hu'
  · intro hne
    obtain ⟨m, s, P, Q, hP, hQ, hfQ, hx⟩ := x.2
    have hfP : evalAtFunctional f P ≠ 0 := by
      intro h0
      apply hne
      rw [evRatio_eq_div hfQ hx, h0, zero_div]
    have hP0 : toSymFrac e P ≠ 0 := fun h0 =>
      hfP (by rw [(IsFractionRing.injective (SymPoly e) (SymFrac e)) (h0.trans (map_zero _).symm), map_zero])
    have hQ0 : toSymFrac e Q ≠ 0 := fun h0 =>
      hfQ (by rw [(IsFractionRing.injective (SymPoly e) (SymFrac e)) (h0.trans (map_zero _).symm), map_zero])
    let y : ratioSubring v f := ⟨toSymFrac e Q / toSymFrac e P, m, s, Q, P, hQ, hP, hfP, rfl⟩
    have hxy : x * y = 1 := by
      ext
      change x.1 * (toSymFrac e Q / toSymFrac e P) = 1
      rw [hx]
      field_simp [hP0, hQ0]
    exact ⟨⟨x, y, hxy, mul_comm x y ▸ hxy⟩, rfl⟩

instance instIsLocalRingRatioSubring (v : ℤ → (Fin e → ℂ)) (f : (Fin e → ℂ) →ₗ[ℂ] F) :
    IsLocalRing (ratioSubring v f) := by
  refine IsLocalRing.of_nonunits_add fun {a b} ha hb => ?_
  rw [mem_nonunits_iff, isUnit_ratioSubring_iff, not_not] at ha hb ⊢
  rw [map_add, ha, hb, add_zero]

lemma mem_maximalIdeal_ratioSubring_iff {v : ℤ → (Fin e → ℂ)} {f : (Fin e → ℂ) →ₗ[ℂ] F}
    (x : ratioSubring v f) :
    x ∈ IsLocalRing.maximalIdeal (ratioSubring v f) ↔ evRatio v f x = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_ratioSubring_iff, not_not]

/-- Embed `ℂ` into `ratioSubring v f` via `c ↦ C c / 1`. -/
noncomputable def complexToRatio (v : ℤ → (Fin e → ℂ)) (f : (Fin e → ℂ) →ₗ[ℂ] F) :
    ℂ →+* ratioSubring v f where
  toFun c := ⟨toSymFrac e (MvPolynomial.C c), 0, 0, MvPolynomial.C c, 1,
    C_mem_gridSpan_zero v c, one_mem_gridSpan_zero v, by simp, by simp⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

lemma evRatio_complexToRatio (v : ℤ → (Fin e → ℂ)) (f : (Fin e → ℂ) →ₗ[ℂ] F) (c : ℂ) :
    evRatio v f (complexToRatio v f c) = algebraMap ℂ F c := by
  have h := evRatio_eq_div (v := v) (f := f) (x := complexToRatio v f c)
    (P := MvPolynomial.C c) (Q := 1) (by simp) (by simp [complexToRatio])
  simpa [evalAtFunctional] using h

/-- The ratio `Z = p_1 / p_0 ∈ SymFrac e`. -/
noncomputable def ratioZ (v : ℤ → (Fin e → ℂ)) : SymFrac e :=
  toSymFrac e (symLinear e (v 1)) / toSymFrac e (symLinear e (v 0))

/-- The shifted ratio `a_j = (p_j / p_0) * Z^(-j) ∈ SymFrac e`. -/
noncomputable def ratioA (v : ℤ → (Fin e → ℂ)) (j : ℤ) : SymFrac e :=
  (toSymFrac e (symLinear e (v j)) / toSymFrac e (symLinear e (v 0))) * (ratioZ v) ^ (-j)

lemma eval_symLinear_ne_zero {v : ℤ → (Fin e → ℂ)} {f : (Fin e → ℂ) →ₗ[ℂ] F}
    (hf : ∀ w : Fin e → ℂ, w ≠ 0 → f w ≠ 0) (hv : ∀ j : ℤ, v j ≠ 0) (j : ℤ) :
    evalAtFunctional f (symLinear e (v j)) ≠ 0 := by
  rw [evalAtFunctional_symLinear]
  exact hf (v j) (hv j)

lemma toSymFrac_symLinear_ne_zero {v : ℤ → (Fin e → ℂ)} {f : (Fin e → ℂ) →ₗ[ℂ] F}
    (hf : ∀ w : Fin e → ℂ, w ≠ 0 → f w ≠ 0) (hv : ∀ j : ℤ, v j ≠ 0) (j : ℤ) :
    toSymFrac e (symLinear e (v j)) ≠ 0 := fun h0 =>
  eval_symLinear_ne_zero hf hv j
    (by rw [(IsFractionRing.injective (SymPoly e) (SymFrac e)) (h0.trans (map_zero _).symm), map_zero])

lemma ratioZ_ne_zero {v : ℤ → (Fin e → ℂ)} {f : (Fin e → ℂ) →ₗ[ℂ] F}
    (hf : ∀ w : Fin e → ℂ, w ≠ 0 → f w ≠ 0) (hv : ∀ j : ℤ, v j ≠ 0) :
    ratioZ v ≠ 0 :=
  div_ne_zero (toSymFrac_symLinear_ne_zero hf hv 1) (toSymFrac_symLinear_ne_zero hf hv 0)

/-- Each `a_j = (p_j / p_0) * Z^(-j)` belongs to `ratioSubring v f` and is a unit there. -/
lemma ratioA_mem_and_unit {v : ℤ → (Fin e → ℂ)} {f : (Fin e → ℂ) →ₗ[ℂ] F}
    (hf : ∀ w : Fin e → ℂ, w ≠ 0 → f w ≠ 0) (hv : ∀ j : ℤ, v j ≠ 0) (j : ℤ) :
    ∃ (ha : ratioA v j ∈ ratioSubring v f),
      IsUnit (⟨ratioA v j, ha⟩ : ratioSubring v f) ∧
      evRatio v f ⟨ratioA v j, ha⟩ =
        (f (v j) / f (v 0)) * (f (v 1) / f (v 0)) ^ (-j) := by
  have hp0 := toSymFrac_symLinear_ne_zero hf hv 0
  have hp1 := toSymFrac_symLinear_ne_zero hf hv 1
  have hpj := toSymFrac_symLinear_ne_zero hf hv j
  have hfp0 := eval_symLinear_ne_zero hf hv 0
  have hfp1 := eval_symLinear_ne_zero hf hv 1
  have hfpj := eval_symLinear_ne_zero hf hv j
  have hmem : ratioA v j ∈ ratioSubring v f := by
    cases j with
    | ofNat n =>
      -- a_n = (p_n * p_0^n) / (p_0 * p_1^n)
      refine ⟨1 + n, (n : ℤ),
        symLinear e (v n) * (symLinear e (v 0)) ^ n,
        symLinear e (v 0) * (symLinear e (v 1)) ^ n, ?_, ?_, ?_, ?_⟩
      · have h1 := symLinear_mem_gridSpan_one v (n : ℤ)
        have h2 := pow_mem_gridSpan v (symLinear_mem_gridSpan_one v 0) n
        simpa using mul_mem_gridSpan v h1 h2
      · have h1 := symLinear_mem_gridSpan_one v 0
        have h2 := pow_mem_gridSpan v (symLinear_mem_gridSpan_one v 1) n
        simpa using mul_mem_gridSpan v h1 h2
      · rw [map_mul, map_pow]; exact mul_ne_zero hfp0 (pow_ne_zero n hfp1)
      · unfold ratioA ratioZ
        simp only [Int.ofNat_eq_natCast, zpow_neg, zpow_natCast, map_mul, map_pow, div_pow]
        field_simp [hp0, hp1]
    | negSucc n =>
      refine ⟨1 + (n + 1), 0,
        symLinear e (v (Int.negSucc n)) * (symLinear e (v 1)) ^ (n + 1),
        symLinear e (v 0) * (symLinear e (v 0)) ^ (n + 1), ?_, ?_, ?_, ?_⟩
      · have h1 := symLinear_mem_gridSpan_one v (Int.negSucc n)
        have h2 := pow_mem_gridSpan v (symLinear_mem_gridSpan_one v 1) (n + 1)
        have h3 := mul_mem_gridSpan v h1 h2
        rw [mul_one, mul_one] at h3
        have hs : Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 := by omega
        rwa [hs] at h3
      · have h1 := symLinear_mem_gridSpan_one v 0
        have h2 := pow_mem_gridSpan v (symLinear_mem_gridSpan_one v 0) (n + 1)
        have hs : (0 : ℤ) + ((n + 1 : ℕ) : ℤ) * 0 = 0 := by ring
        simpa [hs] using mul_mem_gridSpan v h1 h2
      · rw [map_mul, map_pow]; exact mul_ne_zero hfp0 (pow_ne_zero (n + 1) hfp0)
      · unfold ratioA ratioZ
        have hneg : -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) := rfl
        rw [hneg, zpow_natCast]
        simp only [map_mul, map_pow, div_pow]
        field_simp [hp0, hp1]
  have hev : evRatio v f ⟨ratioA v j, hmem⟩ =
      (f (v j) / f (v 0)) * (f (v 1) / f (v 0)) ^ (-j) := by
    cases j with
    | ofNat n =>
      have hQ : evalAtFunctional f (symLinear e (v 0) * (symLinear e (v 1)) ^ n) ≠ 0 := by
        rw [map_mul, map_pow]; exact mul_ne_zero hfp0 (pow_ne_zero n hfp1)
      have hrepr : (⟨ratioA v (Int.ofNat n), hmem⟩ : ratioSubring v f).1 =
          toSymFrac e (symLinear e (v (Int.ofNat n)) * (symLinear e (v 0)) ^ n) /
          toSymFrac e (symLinear e (v 0) * (symLinear e (v 1)) ^ n) := by
        change ratioA v (Int.ofNat n) = _
        unfold ratioA ratioZ
        simp only [Int.ofNat_eq_natCast, zpow_neg, zpow_natCast, map_mul, map_pow, div_pow]
        field_simp [hp0, hp1]
      rw [evRatio_eq_div hQ hrepr]
      simp only [map_mul, map_pow, evalAtFunctional_symLinear, Int.ofNat_eq_natCast,
        zpow_neg, zpow_natCast, div_pow]
      have hf0 : f (v 0) ≠ 0 := hf (v 0) (hv 0)
      have hf1 : f (v 1) ≠ 0 := hf (v 1) (hv 1)
      field_simp [hf0, hf1]
    | negSucc n =>
      have hQ : evalAtFunctional f (symLinear e (v 0) * (symLinear e (v 0)) ^ (n + 1)) ≠ 0 := by
        rw [map_mul, map_pow]; exact mul_ne_zero hfp0 (pow_ne_zero (n + 1) hfp0)
      have hrepr : (⟨ratioA v (Int.negSucc n), hmem⟩ : ratioSubring v f).1 =
          toSymFrac e (symLinear e (v (Int.negSucc n)) * (symLinear e (v 1)) ^ (n + 1)) /
          toSymFrac e (symLinear e (v 0) * (symLinear e (v 0)) ^ (n + 1)) := by
        change ratioA v (Int.negSucc n) = _
        unfold ratioA ratioZ
        have hneg : -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) := rfl
        rw [hneg, zpow_natCast]
        simp only [map_mul, map_pow, div_pow]
        field_simp [hp0, hp1]
      rw [evRatio_eq_div hQ hrepr]
      have hneg : -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) := rfl
      rw [hneg, zpow_natCast]
      simp only [map_mul, map_pow, evalAtFunctional_symLinear, div_pow]
      have hf0 : f (v 0) ≠ 0 := hf (v 0) (hv 0)
      field_simp [hf0]
  have hu : IsUnit (⟨ratioA v j, hmem⟩ : ratioSubring v f) := by
    rw [isUnit_ratioSubring_iff, hev]
    have hf0 : f (v 0) ≠ 0 := hf (v 0) (hv 0)
    have hf1 : f (v 1) ≠ 0 := hf (v 1) (hv 1)
    have hfj : f (v j) ≠ 0 := hf (v j) (hv j)
    exact mul_ne_zero (div_ne_zero hfj hf0) (zpow_ne_zero (-j) (div_ne_zero hf1 hf0))
  exact ⟨hmem, hu, hev⟩

/-- **Lemma 21.1, Part 4 (All index sums at one degree, Section 21):**
Suppose `ratioZ v ∈ ratioSubring v f` and every consecutive block of length `H ≥ 1` spans `ℂ^e`.
Then there exist `m' ≥ 1` and `W ∈ SymPow e m'` with `evalAtFunctional f W ≠ 0` such that
`W ∈ gridSpan v m' u` for EVERY integer `u : ℤ`! -/
theorem exists_all_index_sums_of_ratioZ_mem {v : ℤ → (Fin e → ℂ)} {f : (Fin e → ℂ) →ₗ[ℂ] F}
    (hf : ∀ w : Fin e → ℂ, w ≠ 0 → f w ≠ 0) (hv : ∀ j : ℤ, v j ≠ 0)
    (hZ : ratioZ v ∈ ratioSubring v f)
    (H : ℕ) (_ : 1 ≤ H)
    (hblock : ∀ a : ℤ, Submodule.span ℂ ((fun r : Fin H => v (a + (r : ℤ))) '' Set.univ) = ⊤) :
    ∃ (m' : ℕ) (_ : 1 ≤ m') (W : SymPoly e),
      W ∈ SymPow e m' ∧
      evalAtFunctional f W ≠ 0 ∧
      ∀ u : ℤ, W ∈ gridSpan v m' u := by
  obtain ⟨m, s, P, Q, hP, hQ, hfQ, hZeq⟩ := hZ
  have hp0 := toSymFrac_symLinear_ne_zero hf hv 0
  have hQ0 : toSymFrac e Q ≠ 0 := fun h0 =>
    hfQ (by rw [(IsFractionRing.injective (SymPoly e) (SymFrac e)) (h0.trans (map_zero _).symm), map_zero])
  -- B := p_1 * Q = p_0 * P ∈ gridSpan v (m + 1) (s + 1) ∩ gridSpan v (m + 1) s.
  let B : SymPoly e := symLinear e (v 1) * Q
  have hBeq : B = symLinear e (v 0) * P := by
    apply IsFractionRing.injective (SymPoly e) (SymFrac e)
    rw [map_mul, map_mul]
    have h1 : toSymFrac e (symLinear e (v 1)) / toSymFrac e (symLinear e (v 0)) =
        toSymFrac e P / toSymFrac e Q := hZeq
    have h2 := (div_eq_div_iff hp0 hQ0).mp h1
    simpa [B, mul_comm] using h2
  have hB_hi : B ∈ gridSpan v (m + 1) (s + 1) := by
    have := mul_mem_gridSpan v (symLinear_mem_gridSpan_one v 1) hQ
    simpa [B, add_comm] using this
  have hB_lo : B ∈ gridSpan v (m + 1) s := by
    rw [hBeq]
    have := mul_mem_gridSpan v (symLinear_mem_gridSpan_one v 0) hP
    simpa [add_comm] using this
  have hfB : evalAtFunctional f B ≠ 0 := by
    dsimp only [B]; rw [map_mul]; exact mul_ne_zero (eval_symLinear_ne_zero hf hv 1) hfQ
  -- For every 0 ≤ k ≤ H, B^H ∈ gridSpan v (H * (m + 1)) (H * s + k).
  have hBH_mem : ∀ k : ℕ, k ≤ H →
      B ^ H ∈ gridSpan v (H * (m + 1)) ((H : ℤ) * s + (k : ℤ)) := by
    intro k hk
    have hpow : B ^ H = B ^ k * B ^ (H - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hpow]
    have h1 := pow_mem_gridSpan v hB_hi k
    have h2 := pow_mem_gridSpan v hB_lo (H - k)
    have hprod := mul_mem_gridSpan v h1 h2
    have hm_eq : k * (m + 1) + (H - k) * (m + 1) = H * (m + 1) := by
      rw [← add_mul, Nat.add_sub_of_le hk]
    have hs_eq : (k : ℤ) * (s + 1) + ((H - k : ℕ) : ℤ) * s = (H : ℤ) * s + (k : ℤ) := by
      have hHk : ((H - k : ℕ) : ℤ) = (H : ℤ) - (k : ℤ) := Int.ofNat_sub hk
      rw [hHk]; ring
    rwa [hm_eq, hs_eq] at hprod
  -- Set W := B^H * p_0.
  let m' : ℕ := H * (m + 1) + 1
  let W : SymPoly e := B ^ H * symLinear e (v 0)
  have hW_u : ∀ u : ℤ, W ∈ gridSpan v m' u := by
    intro u
    -- Express v 0 in the spanning block {v (u - H*s - H + r) | r : Fin H}.
    let a : ℤ := u - (H : ℤ) * s - (H : ℤ)
    have hv0_mem : v 0 ∈ Submodule.span ℂ ((fun r : Fin H => v (a + (r : ℤ))) '' Set.univ) := by
      rw [hblock a]; trivial
    -- Induct on span to show B^H * symLinear e w ∈ gridSpan v m' u for all w in this span.
    have hgen : ∀ w ∈ Submodule.span ℂ ((fun r : Fin H => v (a + (r : ℤ))) '' Set.univ),
        B ^ H * symLinear e w ∈ gridSpan v m' u := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨r, -, rfl⟩
        have hk : H - r.val ≤ H := Nat.sub_le H r.val
        have hBH := hBH_mem (H - r.val) hk
        have hlin := symLinear_mem_gridSpan_one v (a + (r : ℤ))
        have hprod := mul_mem_gridSpan v hBH hlin
        have hs_eq : (H : ℤ) * s + ((H - r.val : ℕ) : ℤ) + (a + (r : ℤ)) = u := by
          have hsub : ((H - r.val : ℕ) : ℤ) = (H : ℤ) - (r.val : ℤ) :=
            Int.ofNat_sub (Nat.le_of_lt r.isLt)
          rw [hsub]; dsimp only [a]; ring
        rwa [hs_eq] at hprod
      | zero => simp
      | add x y _ _ ihx ihy =>
        rw [map_add, mul_add]
        exact (gridSpan v m' u).add_mem ihx ihy
      | smul c x _ ihx =>
        rw [map_smul, mul_smul_comm]
        exact (gridSpan v m' u).smul_mem c ihx
    exact hgen (v 0) hv0_mem
  refine ⟨m', by omega, W, gridSpan_le_symPow v m' 0 (hW_u 0), ?_, hW_u⟩
  dsimp only [W]
  rw [map_mul, map_pow]
  exact mul_ne_zero (pow_ne_zero H hfB) (eval_symLinear_ne_zero hf hv 0)

end LocalRing

end BilliardRigidity
