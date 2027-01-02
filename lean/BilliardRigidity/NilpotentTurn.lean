-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BilliardRigidity.Defs
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

namespace BilliardRigidity

/-!
# Nilpotent Formal Variation Algebra and Turn Eigenvalues
# (Proposition 15.2 & Theorem 9.1, Sections 15 & 17.3)

This file formalizes the core algebraic arguments of Sections 15 and 17.3:

1. `prime_cycle_support_card_le` (Proposition 15.2, Section 15):
   on a prime cycle `ZMod q`, any proper nonempty support `J` has `q` distinct cyclic translates,
   forcing `J.card ≤ a` whenever the sum of cardinalities of distinct supports is `≤ q * a`.
2. `nilpotent_of_trivial_adjoint_series` (Proposition 15.2, Section 15):
   if a Lie algebra admits a finite chain of ideals on whose successive quotients the adjoint
   action is trivial, then the Lie algebra is nilpotent.
3. `zeroSum_le_of_shift_invariant_nonconstant` (Theorem 9.1, Section 17.3):
   when `Φ_q(X) = ∑_{i < q} X^i` is irreducible over a field `k`, every cyclic-shift-invariant
   subspace of `ZMod q → k` containing a nonconstant vector contains the entire zero-sum subspace.
4. `first_slot_radical_properties` (Theorem 9.1, Section 17.3):
   for a nilpotent Lie algebra with last nonzero lower central term `γ_l ≠ ⊥`, `γ_{l+1} = ⊥`,
   a nonzero `A`-eigenfunctional `λ` on `γ_l` defines via the right-nested bracket a proper
   `A`-stable ideal `b` containing `[L, L]`, and site-invariance of `λ ∘ B` forces equal
   pullbacks `π_i⁻¹ b = π_j⁻¹ b`.
-/

section PrimeCycleSupport

/-- On a prime cycle `ZMod q`, if `J` is nonempty and proper (`J ≠ Finset.univ`), then the `q`
cyclic translates `t ↦ J.image (· + t)` are pairwise distinct. -/
lemma cyclic_translates_injective {q : ℕ} [Fact q.Prime] {J : Finset (ZMod q)}
    (hne : J.Nonempty) (hprop : J ≠ Finset.univ) :
    Function.Injective (fun t : ZMod q => J.image (· + t)) := by
  intro t₁ t₂ heq
  by_contra hne_t
  let d : ZMod q := t₁ - t₂
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne_t
  have hstep : ∀ x ∈ J, x + d ∈ J := by
    intro x hx
    have hmem : x + t₁ ∈ J.image (· + t₁) := Finset.mem_image_of_mem _ hx
    dsimp only at heq
    have hmem2 : x + t₁ ∈ J.image (· + t₂) := heq ▸ hmem
    rw [Finset.mem_image] at hmem2
    obtain ⟨y, hyJ, hy_eq⟩ := hmem2
    have hy : y = x + d := by
      dsimp only [d]; linear_combination hy_eq
    rwa [← hy]
  obtain ⟨x₀, hx₀⟩ := hne
  have hnat : ∀ k : ℕ, x₀ + (k : ZMod q) * d ∈ J := by
    intro k
    induction k with
    | zero => simpa using hx₀
    | succ k ih =>
      have := hstep _ ih
      convert this using 1
      push_cast; ring
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have : NeZero q := ⟨hq.ne'⟩
  apply hprop
  ext y
  simp only [Finset.mem_univ, iff_true]
  let k : ℕ := ((y - x₀) * d⁻¹).val
  have hk : x₀ + (k : ZMod q) * d = y := by
    simp only [k, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd0, mul_one]
    ring
  rw [← hk]
  exact hnat k

/-- **Proposition 15.2 (Support bound, Section 15):**
If a proper nonempty subset `J ⊂ ZMod q` (`q` prime) has all `q` of its cyclic translates
contained in a finite family `ℱ` of supports with `∑ S ∈ ℱ, S.card ≤ q * a`, then `J.card ≤ a`. -/
theorem prime_cycle_support_card_le {q a : ℕ} [Fact q.Prime]
    (J : Finset (ZMod q)) (hne : J.Nonempty) (hprop : J ≠ Finset.univ)
    (ℱ : Finset (Finset (ZMod q)))
    (htrans : ∀ t : ZMod q, J.image (· + t) ∈ ℱ)
    (hsum : ∑ S ∈ ℱ, S.card ≤ q * a) :
    J.card ≤ a := by
  have hinj := cyclic_translates_injective hne hprop
  let orb : Finset (Finset (ZMod q)) := Finset.univ.image (fun t : ZMod q => J.image (· + t))
  have horb_sub : orb ⊆ ℱ := by
    intro S hS
    rw [Finset.mem_image] at hS
    obtain ⟨t, _, rfl⟩ := hS
    exact htrans t
  have hle : ∑ S ∈ orb, S.card ≤ ∑ S ∈ ℱ, S.card :=
    Finset.sum_le_sum_of_subset horb_sub
  have horb_sum : ∑ S ∈ orb, S.card = q * J.card := by
    rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    have hcard_each : ∀ t : ZMod q, (J.image (· + t)).card = J.card := fun t =>
      Finset.card_image_of_injective J (add_left_injective t)
    calc
      ∑ t : ZMod q, (J.image (· + t)).card = ∑ _t : ZMod q, J.card :=
        Finset.sum_congr rfl fun t _ => hcard_each t
      _ = q * J.card := by simp [ZMod.card]
  have hmul : q * J.card ≤ q * a := by omega
  exact Nat.le_of_mul_le_mul_left hmul (Fact.out : q.Prime).pos

end PrimeCycleSupport

section NilpotentAdjoint

/-- **Proposition 15.2 (Nilpotency from trivial adjoint series, Section 15):**
If a Lie algebra `L` over `K` admits a decreasing chain of Lie ideals `⊤ = I 0 ≥ I 1 ≥ ⋯ ≥ I m = ⊥`
such that `[x, y] ∈ I (k + 1)` whenever `y ∈ I k` (i.e., `ad` acts trivially on every successive
quotient), then `lowerCentralSeries K L L m = ⊥` and `L` is nilpotent (`LieModule.IsNilpotent K L L`). -/
theorem nilpotent_of_trivial_adjoint_series {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {m : ℕ} (I : Fin (m + 1) → LieIdeal K L)
    (hI0 : I 0 = ⊤) (hIm : I (Fin.last m) = ⊥)
    (hstep : ∀ (k : Fin m) (x : L) (y : L), y ∈ I k.castSucc → ⁅x, y⁆ ∈ I k.succ) :
    LieModule.lowerCentralSeries K L L m = ⊥ ∧ LieRing.IsNilpotent L := by
  have hle : ∀ (k : ℕ) (hk : k ≤ m),
      LieModule.lowerCentralSeries K L L k ≤ I ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      have : (⟨0, _⟩ : Fin (m + 1)) = 0 := rfl
      rw [this, hI0]
      exact le_top
    | succ k ih =>
      intro hk
      rw [LieModule.lowerCentralSeries_succ]
      intro z hz
      have hz' : z ∈ (⁅(⊤ : LieIdeal K L), LieModule.lowerCentralSeries K L L k⁆ : LieIdeal K L).toSubmodule := hz
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz'
      have hle_sub : Submodule.span K {m | ∃ x ∈ (⊤ : LieIdeal K L),
          ∃ y ∈ LieModule.lowerCentralSeries K L L k, ⁅x, y⁆ = m} ≤
          (I ⟨k + 1, Nat.lt_succ_of_le hk⟩).toSubmodule := by
        rw [Submodule.span_le]
        rintro _ ⟨x, -, y, hy, rfl⟩
        exact hstep ⟨k, hk⟩ x y (ih (Nat.le_of_lt hk) hy)
      exact hle_sub hz'
  have hbot : LieModule.lowerCentralSeries K L L m = ⊥ := by
    have h1 := hle m le_rfl
    have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
    rw [hlast, hIm] at h1
    exact le_bot_iff.mp h1
  exact ⟨hbot, (LieModule.isNilpotent_iff K L L).mpr ⟨m, hbot⟩⟩

end NilpotentAdjoint

section CyclotomicShift

variable {k : Type*} [Field k]

lemma cyclicShift_pow_apply {q : ℕ} (n : ℕ) (v : ZMod q → k) (j : ZMod q) :
    ((cyclicShift k q ^ n) v) j = v (j + n) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ((cyclicShift k q ^ n) v) (j + 1) = v (j + (n + 1 : ℕ))
    rw [ih (j + 1)]
    push_cast
    ring_nf

lemma aeval_primeCyclotomicPoly_apply {q : ℕ} [NeZero q] (v : ZMod q → k) (j : ZMod q) :
    (Polynomial.aeval (cyclicShift k q) (primeCyclotomicPoly k q) v) j =
      ∑ i : ZMod q, v i := by
  unfold primeCyclotomicPoly
  rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
  have h1 : ∀ i ∈ Finset.range q,
      ((Polynomial.aeval (cyclicShift k q) ((Polynomial.X : Polynomial k) ^ i)) v) j = v (j + i) := by
    intro i _
    rw [map_pow, Polynomial.aeval_X]
    exact cyclicShift_pow_apply i v j
  rw [Finset.sum_congr rfl h1]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  have hfin : (∑ i ∈ Finset.range (m + 1), v (j + (i : ZMod (m + 1)))) =
      ∑ i : ZMod (m + 1), v (j + i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => v (j + (i : ZMod (m + 1)))) (m + 1)]
    refine Finset.sum_congr rfl fun (i : ZMod (m + 1)) _ => ?_
    have hi : ((i.val : ℕ) : ZMod (m + 1)) = i := ZMod.natCast_zmod_val i
    exact congrArg (fun x => v (j + x)) hi
  rw [hfin]
  exact Fintype.sum_equiv (Equiv.addLeft j) (fun i : ZMod (m + 1) => v (j + i))
    (fun i : ZMod (m + 1) => v i) (fun _ => rfl)

lemma natDegree_primeCyclotomicPoly {q : ℕ} (hq : 1 ≤ q) :
    (primeCyclotomicPoly k q).natDegree = q - 1 := by
  unfold primeCyclotomicPoly
  have hcoeff : ∀ n : ℕ, (∑ i ∈ Finset.range q, (Polynomial.X : Polynomial k) ^ i).coeff n =
      if n < q then 1 else 0 := by
    intro n
    change Polynomial.lcoeff k n (∑ i ∈ Finset.range q, (Polynomial.X : Polynomial k) ^ i) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    by_cases hn : n < q
    · rw [ite_eq_left_iff.mpr (fun h => absurd hn h), Finset.sum_eq_single n]
      · simp
      · intro i _ hi; simp [hi.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hn) h
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hn)]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : n ≠ i := by
        have := Finset.mem_range.mp hi; omega
      simp [hne]
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [hcoeff n, ite_eq_right_iff.mpr (fun h => by omega)]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hcoeff (q - 1), ite_eq_left_iff.mpr (fun h => by omega)]
    exact one_ne_zero

lemma finrank_zeroSumSubspace {q : ℕ} [NeZero q] :
    Module.finrank k (zeroSumSubspace k q) = q - 1 := by
  let sumLin : (ZMod q → k) →ₗ[k] k :=
    { toFun := fun v => ∑ i : ZMod q, v i
      map_add' := fun u v => Finset.sum_add_distrib
      map_smul' := fun c v => by simp [← Finset.mul_sum] }
  have hker : zeroSumSubspace k q = LinearMap.ker sumLin := by
    ext v; rfl
  have hsurj : LinearMap.range sumLin = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    refine ⟨Pi.single 0 c, ?_⟩
    simp [sumLin]
  have hrn := LinearMap.finrank_range_add_finrank_ker sumLin
  rw [hsurj, finrank_top, Module.finrank_self, ← hker, Module.finrank_pi, ZMod.card] at hrn
  omega

/-- **Theorem 9.1 (Cyclotomic shift irreducibility, Section 17.3):**
Let `q` be a prime and `k` a field over which `Φ_q(X) = ∑_{i < q} X^i` is irreducible.
If `W ≤ (ZMod q → k)` is invariant under the cyclic shift and contains a nonconstant vector,
then `W` contains the entire zero-sum subspace `zeroSumSubspace k q`. -/
theorem zeroSum_le_of_shift_invariant_nonconstant {q : ℕ} [Fact q.Prime]
    (hirr : Irreducible (primeCyclotomicPoly k q))
    (W : Submodule k (ZMod q → k))
    (hinv : ∀ v ∈ W, cyclicShift k q v ∈ W)
    {v : ZMod q → k} (hvW : v ∈ W) (hv_nonconst : v ∉ constSubspace k q) :
    zeroSumSubspace k q ≤ W := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have : NeZero q := ⟨hq.ne'⟩
  let u : ZMod q → k := cyclicShift k q v - v
  have huW : u ∈ W := W.sub_mem (hinv v hvW) hvW
  have hu_sum : u ∈ zeroSumSubspace k q := by
    change ∑ i : ZMod q, (v (i + 1) - v i) = 0
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ i : ZMod q, v (i + 1) = ∑ i : ZMod q, v i :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod q)) _ _ fun _ => rfl
    rw [hshift, sub_self]
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hv_nonconst
    have hstep : ∀ i : ZMod q, v (i + 1) = v i := fun i =>
      sub_eq_zero.mp (congrFun hu0 i)
    have hnat : ∀ n : ℕ, v (n : ZMod q) = v 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, hstep, ih]
    intro i j
    have hi : v i = v 0 := by rw [← ZMod.natCast_zmod_val i]; exact hnat i.val
    have hj : v j = v 0 := by rw [← ZMod.natCast_zmod_val j]; exact hnat j.val
    exact hi.trans hj.symm
  let ψ : Polynomial k →ₗ[k] (ZMod q → k) :=
    { toFun := fun P => Polynomial.aeval (cyclicShift k q) P u
      map_add' := fun P Q => by simp
      map_smul' := fun c P => by simp [Algebra.smul_def] }
  have hpow_W : ∀ n : ℕ, (cyclicShift k q ^ n) u ∈ W := by
    intro n
    induction n with
    | zero => simpa using huW
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hinv _ ih
  have hpow_zero : ∀ n : ℕ, (cyclicShift k q ^ n) u ∈ zeroSumSubspace k q := by
    intro n
    change ∑ i : ZMod q, ((cyclicShift k q ^ n) u) i = 0
    simp_rw [cyclicShift_pow_apply]
    have hshift : ∑ i : ZMod q, u (i + n) = ∑ i : ZMod q, u i :=
      Fintype.sum_equiv (Equiv.addRight (n : ZMod q)) _ _ fun _ => rfl
    rw [hshift]
    exact hu_sum
  have hrange_le : LinearMap.range ψ ≤ W ⊓ zeroSumSubspace k q := by
    rintro _ ⟨P, rfl⟩
    induction P using Polynomial.induction_on' with
    | add P Q ihP ihQ =>
      rw [map_add]
      exact (W ⊓ zeroSumSubspace k q).add_mem ihP ihQ
    | monomial n c =>
      change Polynomial.aeval (cyclicShift k q) (Polynomial.monomial n c) u ∈ _
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        LinearMap.smul_apply]
      exact (W ⊓ zeroSumSubspace k q).smul_mem c ⟨hpow_W n, hpow_zero n⟩
  let I : Ideal (Polynomial k) :=
    { carrier := {P | ψ P = 0}
      add_mem' := fun {P Q} hP hQ => by show ψ (P + Q) = 0; rw [map_add, hP, hQ, add_zero]
      zero_mem' := map_zero ψ
      smul_mem' := fun R P hP => by
        show Polynomial.aeval (cyclicShift k q) (R * P) u = 0
        rw [map_mul, mul_apply_eq_comp]
        have hP' : Polynomial.aeval (cyclicShift k q) P u = 0 := hP
        rw [hP', map_zero] }
  have hΦ_mem : primeCyclotomicPoly k q ∈ I := by
    show ψ (primeCyclotomicPoly k q) = 0
    ext j
    rw [show ψ (primeCyclotomicPoly k q) j = ∑ i : ZMod q, u i from
      aeval_primeCyclotomicPoly_apply u j]
    exact hu_sum
  have h1_not : (1 : Polynomial k) ∉ I := by
    intro h1
    have : ψ 1 = 0 := h1
    simp [ψ] at this
    exact hu_ne this
  have hI_ne_top : I ≠ ⊤ := fun htop => h1_not (htop ▸ Submodule.mem_top)
  have hmax : (Ideal.span {primeCyclotomicPoly k q}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hirr
  have hI_eq : I = Ideal.span {primeCyclotomicPoly k q} :=
    (hmax.eq_of_le hI_ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hΦ_mem))).symm
  -- Linear map from Fin (q - 1) → k into W ⊓ zeroSumSubspace sending c ↦ ψ (∑ c i X^i).
  let embPoly : (Fin (q - 1) → k) →ₗ[k] Polynomial k :=
    { toFun := fun c => ∑ i : Fin (q - 1), Polynomial.C (c i) * Polynomial.X ^ i.val
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, mul_assoc,
          ← Finset.mul_sum, Polynomial.smul_eq_C_mul] }
  let emb : (Fin (q - 1) → k) →ₗ[k] (ZMod q → k) := ψ.comp embPoly
  have hemb_inj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hPI : embPoly c ∈ I := hc
    rw [hI_eq, Ideal.mem_span_singleton] at hPI
    obtain ⟨Q, hQ⟩ := hPI
    have hemb_coeff : ∀ n : ℕ, (embPoly c).coeff n =
        if h : n < q - 1 then c ⟨n, h⟩ else 0 := by
      intro n
      change Polynomial.lcoeff k n (∑ i : Fin (q - 1), Polynomial.C (c i) * Polynomial.X ^ i.val) = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      by_cases hn : n < q - 1
      · simp only [hn, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin (q - 1))]
        · simp
        · intro i _ hi
          have hne : n ≠ i.val := fun h => hi (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hn, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : n ≠ i.val := by omega
        simp [hne]
    have hP0 : embPoly c = 0 := by
      by_contra hne
      have hQ0 : Q ≠ 0 := fun h0 => hne (by rw [hQ, h0, mul_zero])
      have hΦ0 : primeCyclotomicPoly k q ≠ 0 := hirr.ne_zero
      have hdeg_ge : q - 1 ≤ (embPoly c).natDegree := by
        rw [hQ, Polynomial.natDegree_mul hΦ0 hQ0, natDegree_primeCyclotomicPoly hq]
        omega
      have hlead : (embPoly c).coeff (embPoly c).natDegree = 0 := by
        rw [hemb_coeff]
        simp [show ¬ (embPoly c).natDegree < q - 1 by omega]
      exact Polynomial.leadingCoeff_ne_zero.mpr hne hlead
    ext i
    have hi := congrArg (fun P : Polynomial k => P.coeff i.val) hP0
    rw [hemb_coeff] at hi
    simpa [i.isLt] using hi
  have hrange_emb : LinearMap.range emb ≤ W ⊓ zeroSumSubspace k q := by
    rintro _ ⟨c, rfl⟩
    exact hrange_le ⟨embPoly c, rfl⟩
  have hdim_le : q - 1 ≤ Module.finrank k ↥(W ⊓ zeroSumSubspace k q) := by
    have h1 : Module.finrank k (Fin (q - 1) → k) = q - 1 := Module.finrank_fin_fun k
    rw [← h1, ← LinearMap.finrank_range_of_inj hemb_inj]
    exact Submodule.finrank_mono hrange_emb
  have hdim_ge : Module.finrank k ↥(W ⊓ zeroSumSubspace k q) ≤
      Module.finrank k ↥(zeroSumSubspace k q) :=
    Submodule.finrank_mono inf_le_right
  have heq_sub : W ⊓ zeroSumSubspace k q = zeroSumSubspace k q := by
    refine Submodule.eq_of_le_of_finrank_eq inf_le_right (le_antisymm hdim_ge ?_)
    rw [finrank_zeroSumSubspace]
    exact hdim_le
  exact heq_sub ▸ inf_le_left

end CyclotomicShift

section FirstSlotRadical

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- **Theorem 9.1 (First-slot radical ideal properties, Section 17.3):**
For a nilpotent Lie algebra `L` with `γ_{l+1} L = ⊥`, a Lie automorphism `A : L ≃ₗ⁅K⁆ L`,
and a functional `lam : L →ₗ[K] K` with `lam (A z) = α * lam z` on `γ_l L` (and `lam` nonzero
on some right-nested `(l+1)`-fold commutator):
1. `firstSlotRadical hlast lam` is a **proper** Lie ideal of `L` containing every commutator `⁅a, b⁆`.
2. It is **`A`-stable**: `x ∈ rad → A x ∈ rad`.
3. For any Lie algebra `G` and surjective Lie homomorphisms `π_i : G →ₗ⁅K⁆ L` such that
   `lam (rightNested (fun r => π i (g r)))` is independent of `i` for all `g : Fin (l+1) → G`,
   all pullbacks `rad.comap (π i)` coincide. -/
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
      ∀ i j : ι, b.comap (π i) = b.comap (π j)) := by
  intro b
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro htop
    obtain ⟨x, hx⟩ := hnondeg
    have hmem : x 0 ∈ b := htop ▸ LieSubmodule.mem_top (x 0)
    have h0 := hmem (Fin.tail x)
    rw [Fin.cons_self_tail] at h0
    exact hx h0
  · intro a b' y
    rw [rightNested_head_lie_eq_zero hlast a b' y, map_zero]
  · intro x hx y
    let y' : Fin l → L := fun r => A.symm (y r)
    have hcons : Fin.cons (A x) y = (A : L →ₗ⁅K⁆ L) ∘ Fin.cons x y' := by
      ext r
      refine Fin.cases ?_ ?_ r
      · rfl
      · intro r'; simp [y']
    rw [hcons, ← rightNested_map (A : L →ₗ⁅K⁆ L) (Fin.cons x y')]
    change lam (A (rightNested (Fin.cons x y'))) = 0
    rw [heigen _ (rightNested_mem_lowerCentralSeries _), hx y', mul_zero]
  · intro G _ _ ι π hsurj hagree i j
    ext g
    constructor
    · intro hgi y
      choose lifts hlifts using fun r : Fin l => hsurj j (y r)
      let gl : Fin (l + 1) → G := Fin.cons g lifts
      have heq := hagree i j gl
      have hLHS : (fun r : Fin (l + 1) => π i (gl r)) =
          Fin.cons (π i g) (fun r => π i (lifts r)) := by
        ext r; refine Fin.cases rfl (fun _ => rfl) r
      have hRHS : (fun r : Fin (l + 1) => π j (gl r)) = Fin.cons (π j g) y := by
        ext r; refine Fin.cases rfl (fun r' => hlifts r') r
      rw [hLHS, hRHS] at heq
      exact heq.symm.trans (hgi (fun r => π i (lifts r)))
    · intro hgj y
      choose lifts hlifts using fun r : Fin l => hsurj i (y r)
      let gl : Fin (l + 1) → G := Fin.cons g lifts
      have heq := hagree j i gl
      have hLHS : (fun r : Fin (l + 1) => π j (gl r)) =
          Fin.cons (π j g) (fun r => π j (lifts r)) := by
        ext r; refine Fin.cases rfl (fun _ => rfl) r
      have hRHS : (fun r : Fin (l + 1) => π i (gl r)) = Fin.cons (π i g) y := by
        ext r; refine Fin.cases rfl (fun r' => hlifts r') r
      rw [hLHS, hRHS] at heq
      exact heq.symm.trans (hgj (fun r => π j (lifts r)))

end FirstSlotRadical

end BilliardRigidity
