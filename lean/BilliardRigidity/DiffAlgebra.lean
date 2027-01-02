-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

namespace BilliardRigidity

/-!
# Differential-Algebraic Descent Core (Section 10.1, Lemma 10.2)

This file formalizes the differential-algebraic machinery of Lemma 10.2 (Section 10.1):

1. `exists_horizontal_basis_of_stable`: every `D`-stable `L`-submodule of `Fin n → L` admits
   an `L`-basis of horizontal (constant) vectors via reduced row echelon pivot projection.
2. `deriv_aeval_eq`: chain rule `D_E (aeval a P) = aeval a P' * D_E a + aeval a (P^{D_L})`.
3. `trace_descent_of_deriv_mem`: in char 0, if `(E, D_E)` extends `(L, D_L)` with the same
   constants and `a : E` is algebraic over `L` with `D_E a ∈ L`, then `a ∈ L`.
4. `pv_log_deriv_identity`: for an invertible matrix `M` satisfying `D M = A M` and any
   derivation `δ` commuting with `D`, `D (M⁻¹ * δ M) = M⁻¹ * (δ A) * M`.
5. `fv_lem_infdescent_filtered`: filtered differential module descent (Lemma 10.2).
-/

section HorizontalBasis

variable {L : Type*} [Field L]

/-- Coordinate restriction from a subspace `W ≤ (Fin n → L)` to a subset of coordinates `P`. -/
def coordProj {n : ℕ} (W : Submodule L (Fin n → L)) (P : Finset (Fin n)) :
    W →ₗ[L] (P → L) where
  toFun w p := w.1 p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Helper: given a subspace `W ≤ (Fin n → L)`, there exists a subset `P : Finset (Fin n)`
such that the coordinate restriction `coordProj W P : W →ₗ[L] (P → L)` is bijective. -/
lemma exists_pivot_finset_bijective {n : ℕ} (W : Submodule L (Fin n → L)) :
    ∃ P : Finset (Fin n), Function.Bijective (coordProj W P) := by
  classical
  have huniv : Function.Injective (coordProj W Finset.univ) := by
    intro w₁ w₂ h
    ext i
    exact congrFun h ⟨i, Finset.mem_univ i⟩
  have hcard : ∃ k : ℕ, ∃ P : Finset (Fin n), P.card = k ∧ Function.Injective (coordProj W P) :=
    ⟨Finset.univ.card, Finset.univ, rfl, huniv⟩
  let k := Nat.find hcard
  obtain ⟨P, hPcard, hPinj⟩ := Nat.find_spec hcard
  refine ⟨P, hPinj, ?_⟩
  by_contra hnsurj
  have hne_top : LinearMap.range (coordProj W P) ≠ ⊤ := fun htop =>
    hnsurj (LinearMap.range_eq_top.mp htop)
  obtain ⟨φ, hφ_ne, hφ_ker⟩ :
      ∃ φ : (P → L) →ₗ[L] L, φ ≠ 0 ∧ ∀ w : W, φ (coordProj W P w) = 0 := by
    let R := LinearMap.range (coordProj W P)
    obtain ⟨v, hv⟩ : ∃ v : P → L, v ∉ R := by
      by_contra h; push Not at h
      exact hne_top (Submodule.eq_top_iff'.mpr h)
    let b := Module.Basis.ofVectorSpace L ((P → L) ⧸ R)
    have hqv : R.mkQ v ≠ 0 := by
      intro h0
      exact hv ((Submodule.Quotient.mk_eq_zero R).mp h0)
    have hrepr : b.repr (R.mkQ v) ≠ 0 := fun h0 => hqv (b.repr.injective (h0.trans (map_zero _).symm))
    obtain ⟨i, hi⟩ : ∃ i, b.repr (R.mkQ v) i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hrepr (Finsupp.ext hall)
    let φ : (P → L) →ₗ[L] L :=
      { toFun := fun x => b.repr (R.mkQ x) i
        map_add' := fun x y => by simp
        map_smul' := fun c x => by simp }
    refine ⟨φ, fun h0 => ?_, fun w => ?_⟩
    · have hφv : φ v = 0 := by rw [h0]; rfl
      exact hi hφv
    · show b.repr (R.mkQ (coordProj W P w)) i = 0
      have hmw : R.mkQ (coordProj W P w) = 0 :=
        (Submodule.Quotient.mk_eq_zero R).mpr (LinearMap.mem_range_self _ w)
      simp [hmw]
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : P, φ (Pi.single p₀ 1) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hφ_ne
    refine LinearMap.ext fun x => ?_
    have hx : x = ∑ p : P, x p • Pi.single p (1 : L) := by
      ext q; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    simp [hall]
  have hP'_inj : Function.Injective (coordProj W (P.erase p₀.1)) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    apply hPinj
    rw [map_zero]
    ext p
    by_cases hp : p = p₀
    · rw [hp]
      have hzero := hφ_ker w
      have hdecomp : coordProj W P w = ∑ q : P, (coordProj W P w q) • Pi.single q (1 : L) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at hzero
      have hother : ∀ q : P, q ≠ p₀ → coordProj W P w q = 0 := by
        intro q hq
        have hq' : q.1 ∈ P.erase p₀.1 := Finset.mem_erase.mpr ⟨fun h => hq (Subtype.ext h), q.2⟩
        exact congrFun hw ⟨q.1, hq'⟩
      have hsum_single :
          (∑ q : P, coordProj W P w q • φ (Pi.single q 1)) =
          coordProj W P w p₀ * φ (Pi.single p₀ 1) := by
        rw [Finset.sum_eq_single p₀]
        · simp [smul_eq_mul]
        · intro q _ hq; simp [hother q hq]
        · intro h; exact absurd (Finset.mem_univ p₀) h
      simp only [map_smul] at hzero
      rw [hsum_single] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right hp₀
    · have hp' : p.1 ∈ P.erase p₀.1 := Finset.mem_erase.mpr ⟨fun h => hp (Subtype.ext h), p.2⟩
      exact congrFun hw ⟨p.1, hp'⟩
  have hlt : (P.erase p₀.1).card < k := by
    have hpos : 0 < P.card := Finset.card_pos.mpr ⟨p₀.1, p₀.2⟩
    have herase : (P.erase p₀.1).card = P.card - 1 := Finset.card_erase_of_mem p₀.2
    omega
  exact Nat.find_min hcard hlt ⟨P.erase p₀.1, rfl, hP'_inj⟩

/-- **Horizontal basis of a differential submodule (Lemma 10.2, Section 10.1):**
Every `D`-stable `L`-submodule `W ≤ (Fin n → L)` admits a finite `L`-basis consisting of
horizontal (coordinatewise `D`-constant) vectors. -/
theorem exists_horizontal_basis_of_stable {n : ℕ} (D : Derivation ℤ L L)
    (W : Submodule L (Fin n → L))
    (hstable : ∀ w ∈ W, (fun i => D (w i)) ∈ W) :
    ∃ (P : Finset (Fin n)) (b : Module.Basis P L W),
      ∀ (p : P) (i : Fin n), D ((b p).1 i) = 0 := by
  obtain ⟨P, hbij⟩ := exists_pivot_finset_bijective W
  let e : W ≃ₗ[L] (P → L) := LinearEquiv.ofBijective (coordProj W P) hbij
  let b : Module.Basis P L W := (Pi.basisFun L P).map e.symm
  refine ⟨P, b, fun p => ?_⟩
  have hmem : (fun i => D ((b p).1 i)) ∈ W := hstable (b p).1 (b p).2
  let dw : W := ⟨fun i => D ((b p).1 i), hmem⟩
  have hedw : e dw = 0 := by
    ext q
    show D ((b p).1 q.1) = 0
    have hbp : (b p).1 q.1 = (e (b p)) q := rfl
    rw [hbp]
    have heb : e (b p) = Pi.single p (1 : L) := by
      simp [b, e]
    rw [heb]
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [Pi.single_eq_of_ne hqp]
  have hdw0 : dw = 0 := e.injective (hedw.trans (map_zero e).symm)
  intro i
  exact congrFun (congrArg Subtype.val hdw0) i

end HorizontalBasis

section TraceDescent

variable {L E : Type*} [Field L] [Field E] [Algebra L E]

/-- Apply a derivation `D : Derivation ℤ L L` coefficientwise to a polynomial `P ∈ L[X]`. -/
noncomputable def mapDerivPoly (D : Derivation ℤ L L) (P : Polynomial L) : Polynomial L :=
  P.sum fun n a => Polynomial.monomial n (D a)

@[simp]
lemma coeff_mapDerivPoly (D : Derivation ℤ L L) (P : Polynomial L) (n : ℕ) :
    (mapDerivPoly D P).coeff n = D (P.coeff n) := by
  unfold mapDerivPoly
  rw [Polynomial.coeff_sum, Polynomial.sum_def]
  simp only [Polynomial.coeff_monomial]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd hn h
  · have h0 : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    rw [h0, map_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkn : k ≠ n := fun h => hn (h ▸ hk)
    simp [hkn]

lemma mapDerivPoly_add (D : Derivation ℤ L L) (P Q : Polynomial L) :
    mapDerivPoly D (P + Q) = mapDerivPoly D P + mapDerivPoly D Q := by
  ext n
  simp

lemma mapDerivPoly_monomial (D : Derivation ℤ L L) (n : ℕ) (c : L) :
    mapDerivPoly D (Polynomial.monomial n c) = Polynomial.monomial n (D c) := by
  ext k
  simp only [coeff_mapDerivPoly, Polynomial.coeff_monomial]
  by_cases h : n = k
  · subst h; simp
  · simp [h]

/-- Chain rule for a differential field extension `(E, D_E) / (L, D_L)` applied to `aeval a P`. -/
lemma deriv_aeval_eq (D_L : Derivation ℤ L L) (D_E : Derivation ℤ E E)
    (hcompat : ∀ x : L, D_E (algebraMap L E x) = algebraMap L E (D_L x))
    (a : E) (P : Polynomial L) :
    D_E (Polynomial.aeval a P) =
      Polynomial.aeval a (Polynomial.derivative P) * D_E a +
      Polynomial.aeval a (mapDerivPoly D_L P) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [map_add, mapDerivPoly_add, add_mul, ihP, ihQ]
    ring
  | monomial n c =>
    rw [mapDerivPoly_monomial]
    simp only [Polynomial.aeval_monomial, Derivation.leibniz, smul_eq_mul, hcompat,
      Polynomial.derivative_monomial]
    have hpow : D_E (a ^ n) = (n : E) * a ^ (n - 1) * D_E a := by
      induction n with
      | zero => simp [Derivation.map_one_eq_zero]
      | succ k ih =>
        rw [pow_succ, Derivation.leibniz, ih]
        cases k with
        | zero =>
          simp only [pow_zero, Nat.cast_zero, zero_mul, smul_eq_mul, mul_zero,
            add_zero, Nat.zero_add, Nat.sub_self, Nat.cast_one, one_mul]
        | succ m =>
          simp only [smul_eq_mul, Nat.add_sub_cancel]
          push_cast
          rw [pow_succ]
          ring
    rw [hpow]
    cases n with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add, map_zero, mul_one, one_mul]
    | succ k =>
      simp only [map_mul, map_natCast, Nat.add_sub_cancel]
      ring

/-- **Algebraic trace descent (Lemma 10.2, Section 10.1):**
In characteristic zero, if `(E, D_E)` is a differential field extension of `(L, D_L)` with the
same constants (`∀ x : E, D_E x = 0 → x ∈ Set.range (algebraMap L E)`), and `a : E` is
algebraic over `L` with `D_E a ∈ Set.range (algebraMap L E)`, then `a ∈ Set.range (algebraMap L E)`. -/
theorem trace_descent_of_deriv_mem [CharZero L]
    (D_L : Derivation ℤ L L) (D_E : Derivation ℤ E E)
    (hcompat : ∀ x : L, D_E (algebraMap L E x) = algebraMap L E (D_L x))
    (hconst : ∀ x : E, D_E x = 0 → x ∈ Set.range (algebraMap L E))
    {a : E} (halg : IsAlgebraic L a)
    (hDa : D_E a ∈ Set.range (algebraMap L E)) :
    a ∈ Set.range (algebraMap L E) := by
  obtain ⟨b, hb⟩ := hDa
  let P := minpoly L a
  have hP_monic : P.Monic := minpoly.monic halg.isIntegral
  have hd_pos : 0 < P.natDegree := minpoly.natDegree_pos halg.isIntegral
  let d := P.natDegree
  let Q : Polynomial L := Polynomial.C b * Polynomial.derivative P + mapDerivPoly D_L P
  have hQa : Polynomial.aeval a Q = 0 := by
    have h0 : D_E (Polynomial.aeval a P) = 0 := by
      rw [minpoly.aeval L a, map_zero]
    rw [deriv_aeval_eq D_L D_E hcompat a P] at h0
    simp only [Q, map_add, map_mul, Polynomial.aeval_C]
    rw [← hb] at h0
    linear_combination h0
  have hQ_coeff_ge : ∀ k ≥ d, Q.coeff k = 0 := by
    intro k hk
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
      coeff_mapDerivPoly]
    have h1 : P.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : D_L (P.coeff k) = 0 := by
      by_cases hkd : k = d
      · subst hkd
        have hlc : P.coeff P.natDegree = 1 := hP_monic.leadingCoeff
        rw [hlc, Derivation.map_one_eq_zero]
      · have h0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0, map_zero]
    simp [h1, h2]
  have hQ_zero : Q = 0 := by
    by_contra hQne
    have hdeg_lt : Q.degree < P.degree := by
      rw [Polynomial.degree_eq_natDegree hQne, Polynomial.degree_eq_natDegree hP_monic.ne_zero]
      exact WithBot.coe_lt_coe.mpr (by
        by_contra hge
        push Not at hge
        exact Polynomial.leadingCoeff_ne_zero.mpr hQne (hQ_coeff_ge Q.natDegree hge))
    have hQ_monic : (Polynomial.C (Q.leadingCoeff)⁻¹ * Q).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hQne)]
    have hQ_monic_aeval : Polynomial.aeval a (Polynomial.C (Q.leadingCoeff)⁻¹ * Q) = 0 := by
      rw [map_mul, hQa, mul_zero]
    have hmin := minpoly.min L a hQ_monic hQ_monic_aeval
    have hdeg_eq : (Polynomial.C (Q.leadingCoeff)⁻¹ * Q).degree = Q.degree :=
      Polynomial.degree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQne))
    rw [hdeg_eq] at hmin
    exact not_lt_of_ge hmin hdeg_lt
  have hcoeff := congrArg (fun R : Polynomial L => R.coeff (d - 1)) hQ_zero
  simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
    coeff_mapDerivPoly, Polynomial.coeff_zero] at hcoeff
  have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
  have hd_cast : ((d - 1 : ℕ) : L) + 1 = (d : L) := by exact_mod_cast hd_sub
  rw [hd_sub, show P.coeff d = 1 from hP_monic.leadingCoeff, one_mul, hd_cast] at hcoeff
  have hd_ne : (d : L) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let c : L := -(P.coeff (d - 1)) / (d : L)
  have hDc : D_L c = b := by
    have hDnat : D_L (d : L) = 0 := by
      have h1 : (d : L) = (d : ℤ) • (1 : L) := by simp
      rw [h1, map_zsmul, Derivation.map_one_eq_zero, smul_zero]
    have hcast : D_L ((d : L) * c) = (d : L) * D_L c := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDnat, mul_zero, add_zero]
    have hmul : (d : L) * c = -(P.coeff (d - 1)) := by
      dsimp only [c]; field_simp [hd_ne]
    rw [hmul, map_neg] at hcast
    have hbc : (d : L) * b = -(D_L (P.coeff (d - 1))) := by
      linear_combination hcoeff
    exact mul_left_cancel₀ hd_ne (hcast.symm.trans hbc.symm)
  have hdiff_const : D_E (a - algebraMap L E c) = 0 := by
    rw [map_sub, hcompat, hDc, hb, sub_self]
  obtain ⟨r, hr⟩ := hconst (a - algebraMap L E c) hdiff_const
  refine ⟨r + c, ?_⟩
  rw [map_add, hr]
  ring

/-- **Picard–Vessiot logarithmic derivative identity (Lemma 10.2, Section 10.1):**
For an invertible matrix `M` over a differential ring with `D M = A * M`, any commuting
derivation `δ` satisfies `D (M⁻¹ * δ M) = M⁻¹ * (δ A) * M`. -/
theorem pv_log_deriv_identity {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D δ : Derivation ℤ R R) (hcomm : ∀ r : R, D (δ r) = δ (D r))
    (M Minv A : Matrix ι ι R)
    (hleft : Minv * M = 1) (hright : M * Minv = 1)
    (hsys : M.map D = A * M) :
    (Minv * M.map δ).map D = Minv * A.map δ * M := by
  have hmap_mul : ∀ (f : Derivation ℤ R R) (X Y : Matrix ι ι R),
      (X * Y).map f = X.map f * Y + X * Y.map f := by
    intro f X Y
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
      Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      refine Finset.sum_congr rfl fun k _ => by ring
  have hprod : M * (Minv * M.map δ) = M.map δ := by
    rw [← Matrix.mul_assoc, hright, Matrix.one_mul]
  have hDprod := congrArg (Matrix.map · D) hprod
  rw [hmap_mul D M (Minv * M.map δ)] at hDprod
  have hswap : (M.map δ).map D = (M.map D).map δ := by
    ext i j; simp [hcomm]
  rw [hswap, hsys, hmap_mul δ A M] at hDprod
  have hcancel : A * M * (Minv * M.map δ) = A * M.map δ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M Minv, hright, Matrix.one_mul]
  rw [hcancel] at hDprod
  have hMmul : M * (Minv * M.map δ).map D = A.map δ * M := by
    have hsub := congrArg (fun X => X - A * M.map δ) hDprod
    simpa [add_comm, add_left_comm, add_assoc] using hsub
  calc
    (Minv * M.map δ).map D
        = 1 * (Minv * M.map δ).map D := (Matrix.one_mul _).symm
    _ = (Minv * M) * (Minv * M.map δ).map D := by rw [hleft]
    _ = Minv * (M * (Minv * M.map δ).map D) := Matrix.mul_assoc _ _ _
    _ = Minv * (A.map δ * M) := by rw [hMmul]
    _ = Minv * A.map δ * M := (Matrix.mul_assoc _ _ _).symm

/-- **Lemma 10.2 (Filtered differential module descent, Section 10.1):**
Let `(L, D_L)` be a char-0 differential field, `(E, D_E)` an algebraic differential field extension
with the same constants, and `M` an `L`-module with a `D_L`-semilinear operator `ℒ` admitting a
finite filtration `0 = F 0 ≤ F 1 ≤ ⋯ ≤ F s = ⊤` whose successive quotients have horizontal
generating lifts (`∀ i < s`, `F (i+1)` is spanned over `L` by `F i` and elements `x` with
`ℒ x ∈ F i`). Then every `L`-linear map `φ : M →ₗ[L] E` intertwining `ℒ` and `D_E` maps `M`
into `Set.range (algebraMap L E)`. -/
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
    ∀ x : M, φ x ∈ Set.range (algebraMap L E) := by
  have hind : ∀ (k : ℕ) (hk : k ≤ s) (x : M), x ∈ F ⟨k, Nat.lt_succ_of_le hk⟩ →
      φ x ∈ Set.range (algebraMap L E) := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      have hx0 : x = 0 := by
        have : (⟨0, _⟩ : Fin (s + 1)) = 0 := rfl
        rw [this, hF0] at hx
        simpa using hx
      rw [hx0, map_zero]
      exact ⟨0, map_zero _⟩
    | succ k ih =>
      intro hk x hx
      let i : Fin s := ⟨k, hk⟩
      have hx' : x ∈ F i.castSucc ⊔ Submodule.span L {y : M | y ∈ F i.succ ∧ ℒ y ∈ F i.castSucc} :=
        hstep i hx
      let S : Submodule L M :=
        { carrier := {y : M | φ y ∈ Set.range (algebraMap L E)}
          add_mem' := by
            rintro y₁ y₂ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
            exact ⟨c₁ + c₂, by rw [map_add, map_add, hc₁, hc₂]⟩
          zero_mem' := ⟨0, by simp⟩
          smul_mem' := by
            rintro r y ⟨c, hc⟩
            refine ⟨r * c, ?_⟩
            rw [map_mul, hc, map_smul, Algebra.smul_def] }
      have hle : F i.castSucc ⊔ Submodule.span L {y : M | y ∈ F i.succ ∧ ℒ y ∈ F i.castSucc} ≤ S := by
        refine sup_le ?_ (Submodule.span_le.mpr ?_)
        · intro y hy
          exact ih (Nat.le_of_lt hk) y hy
        · rintro y ⟨_, hLy⟩
          have hDy : D_E (φ y) ∈ Set.range (algebraMap L E) := by
            rw [hintertwine y]
            exact ih (Nat.le_of_lt hk) (ℒ y) hLy
          exact trace_descent_of_deriv_mem D_L D_E hcompat hconst (halg.isAlgebraic (φ y)) hDy
      exact hle hx'
  intro x
  refine hind s le_rfl x ?_
  have hlast : (⟨s, Nat.lt_succ_self s⟩ : Fin (s + 1)) = Fin.last s := rfl
  rw [hlast, hFs]
  trivial

end TraceDescent

end BilliardRigidity
