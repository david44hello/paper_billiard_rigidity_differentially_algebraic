-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace BilliardRigidity

/-!
# Eigenvector Independence and Two-Block Determinant Algebraicity
# (Section 21, Lemma 21.1, Part 3a)

This file proves:
1. `eigenvectors_linearIndependent_of_inj` and `not_injective_eigenvalues_fin_succ`:
   nonzero eigenvectors with pairwise distinct eigenvalues are linearly independent.
2. `exists_linearMap_of_relations`: any family of target vectors preserving all finite complex
   linear relations among a spanning family `{v_j}` defines a `ℂ`-linear map on `ℂ^e`.
3. `two_block_det_mem_complex`: the `2e × 2e` two-block determinant over `ℂ[X]` has nonzero
   leading coefficient `(-1)^e det(B₁) det(B₂)`, forcing any common ratio `lam ∈ Ω` to lie in `ℂ`.
-/

section Eigenvectors

/-- Nonzero eigenvectors of an endomorphism `T : V →ₗ[K] V` with pairwise distinct eigenvalues
are linearly independent. -/
lemma eigenvectors_linearIndependent_of_inj {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) :
    ∀ {k : ℕ} (u : Fin k → V) (α : Fin k → K),
      (∀ i, u i ≠ 0) →
      Function.Injective α →
      (∀ i, T (u i) = α i • u i) →
      LinearIndependent K u := by
  intro k
  induction k with
  | zero =>
    intro u _ _ _ _
    exact linearIndependent_empty_type
  | succ k ih =>
    intro u α hu hα hT
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hdiff : ∑ i : Fin k, (c i.succ * (α i.succ - α 0)) • u i.succ = 0 := by
      have h1 : T (∑ i : Fin (k + 1), c i • u i) - α 0 • (∑ i : Fin (k + 1), c i • u i) = 0 := by
        rw [hc, map_zero, smul_zero, sub_self]
      rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Fin.sum_univ_succ] at h1
      simp only [map_smul, hT, smul_smul] at h1
      have hzero0 : c 0 * α 0 - α 0 * c 0 = 0 := by ring
      have h0 : (c 0 * α 0) • u 0 - (α 0 * c 0) • u 0 = 0 := by
        rw [← sub_smul, hzero0, zero_smul]
      rw [h0, zero_add] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_sub, sub_smul, mul_comm (α 0) (c i.succ)]
    have hind_tail : LinearIndependent K (fun i : Fin k => u i.succ) :=
      ih (fun i => u i.succ) (fun i => α i.succ)
        (fun i => hu i.succ)
        (fun i j h => Fin.succ_injective _ (hα h))
        (fun i => hT i.succ)
    have htail_coeff : ∀ i : Fin k, c i.succ * (α i.succ - α 0) = 0 :=
      (Fintype.linearIndependent_iff.mp hind_tail) _ hdiff
    have hc_succ : ∀ i : Fin k, c i.succ = 0 := by
      intro i
      have hne : α i.succ - α 0 ≠ 0 :=
        sub_ne_zero.mpr (fun h => Fin.succ_ne_zero i (hα h))
      exact (mul_eq_zero.mp (htail_coeff i)).resolve_right hne
    have hc0 : c 0 = 0 := by
      rw [Fin.sum_univ_succ] at hc
      have hrest : ∑ i : Fin k, c i.succ • u i.succ = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hc_succ i, zero_smul]
      rw [hrest, add_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right (hu 0)
    intro i
    refine Fin.cases hc0 hc_succ i

/-- An endomorphism of `Fin e → ℂ` cannot have `e + 1` nonzero eigenvectors with pairwise
distinct eigenvalues. -/
lemma not_injective_eigenvalues_fin_succ {e : ℕ}
    (T : (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ))
    (u : Fin (e + 1) → (Fin e → ℂ)) (α : Fin (e + 1) → ℂ)
    (hu : ∀ i, u i ≠ 0) (hα : Function.Injective α)
    (hT : ∀ i, T (u i) = α i • u i) : False := by
  have hind := eigenvectors_linearIndependent_of_inj T u α hu hα hT
  have hle := hind.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hle
  omega

/-- Given a family `v : ℤ → (Fin e → ℂ)` spanning `ℂ^e` and targets `w : ℤ → W`, if every
finite complex linear relation `∑ j ∈ J, c j • v j = 0` implies `∑ j ∈ J, c j • w j = 0`,
then there exists a `ℂ`-linear map `T : (Fin e → ℂ) →ₗ[ℂ] W` with `T (v j) = w j` for all `j`. -/
lemma exists_linearMap_of_relations {e : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (v : ℤ → (Fin e → ℂ)) (w : ℤ → W)
    (hspan : Submodule.span ℂ (Set.range v) = ⊤)
    (hrel : ∀ (J : Finset ℤ) (c : ℤ → ℂ),
      (∑ j ∈ J, c j • v j = 0) → ∑ j ∈ J, c j • w j = 0) :
    ∃ T : (Fin e → ℂ) →ₗ[ℂ] W, ∀ j : ℤ, T (v j) = w j := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent ℂ (Set.range v)
  have htop : Submodule.span ℂ (Set.range ((↑) : s → (Fin e → ℂ))) = ⊤ := by
    simpa using hs_span.trans hspan
  let bas : Module.Basis s ℂ (Fin e → ℂ) := Module.Basis.mk hs_indep htop.ge
  have : Finite s := Module.Finite.finite_basis bas
  let : Fintype s := Fintype.ofFinite s
  choose idx hidx using fun x : s => hs_sub x.2
  let T : (Fin e → ℂ) →ₗ[ℂ] W := bas.constr ℂ (fun x : s => w (idx x))
  refine ⟨T, fun j => ?_⟩
  let c : s → ℂ := fun x => bas.repr (v j) x
  have hvj : v j = ∑ x : s, c x • v (idx x) := by
    have h1 := (bas.sum_repr (v j)).symm
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [c, bas, hidx x]
  have hTvj : T (v j) = ∑ x : s, c x • w (idx x) := by
    have h1 := (bas.sum_repr (v j)).symm
    conv_lhs => rw [h1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, Module.Basis.constr_basis]
  let J : Finset ℤ := insert j (Finset.univ.image idx)
  let coeff : ℤ → ℂ := fun k =>
    (∑ x : s, if idx x = k then c x else 0) - (if k = j then 1 else 0)
  have hsum_v : ∑ k ∈ J, coeff k • v k = 0 := by
    have h1 : ∑ k ∈ J, (∑ x : s, if idx x = k then c x else 0) • v k =
        ∑ x : s, c x • v (idx x) := by
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (idx x)]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro hnot
        exact absurd (Finset.mem_insert_of_mem (Finset.mem_image_of_mem idx (Finset.mem_univ x))) hnot
    have h2 : ∑ k ∈ J, (if k = j then (1 : ℂ) else 0) • v k = v j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · intro hnot; exact absurd (Finset.mem_insert_self j _) hnot
    simp only [coeff, sub_smul, Finset.sum_sub_distrib, h1, h2, hvj, sub_self]
  have hsum_w : ∑ k ∈ J, coeff k • w k = 0 := hrel J coeff hsum_v
  have h1w : ∑ k ∈ J, (∑ x : s, if idx x = k then c x else 0) • w k =
      ∑ x : s, c x • w (idx x) := by
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (idx x)]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hnot
      exact absurd (Finset.mem_insert_of_mem (Finset.mem_image_of_mem idx (Finset.mem_univ x))) hnot
  have h2w : ∑ k ∈ J, (if k = j then (1 : ℂ) else 0) • w k = w j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro hnot; exact absurd (Finset.mem_insert_self j _) hnot
  simp only [coeff, sub_smul, Finset.sum_sub_distrib, h1w, h2w] at hsum_w
  rw [hTvj]
  exact sub_eq_zero.mp hsum_w

end Eigenvectors

section TwoBlockDeterminant

/-- **Two-block determinant algebraicity (Lemma 21.1, Section 21):**
Let `b₁ b₂ : Fin e → ℕ` satisfy `b₁ r < b₂ s` for all `r, s : Fin e` (`e ≥ 1`), with both
matrices `r c ↦ v (b₁ r) c` and `r c ↦ v (b₂ r) c` having nonzero determinant.
Let `Ω` be a field over `ℂ`, `f_Ω g_Ω : (Fin e → ℂ) →ₗ[ℂ] Ω` with `f_Ω ≠ 0`, and `lam : Ω`
satisfy `g_Ω (v (b₁ r)) = lam ^ (b₁ r) * f_Ω (v (b₁ r))` and
`g_Ω (v (b₂ r)) = lam ^ (b₂ r) * f_Ω (v (b₂ r))` for all `r : Fin e`.
Then `lam ∈ Set.range (algebraMap ℂ Ω)`. -/
theorem two_block_det_mem_complex {e : ℕ} (he : 1 ≤ e)
    {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (v : ℤ → (Fin e → ℂ))
    (b₁ b₂ : Fin e → ℕ)
    (hlt : ∀ r s : Fin e, b₁ r < b₂ s)
    (hdet₁ : (Matrix.of fun r c => v (b₁ r : ℤ) c).det ≠ 0)
    (hdet₂ : (Matrix.of fun r c => v (b₂ r : ℤ) c).det ≠ 0)
    (f_Ω g_Ω : (Fin e → ℂ) →ₗ[ℂ] Ω) (hf_ne : f_Ω ≠ 0)
    (lam : Ω)
    (h₁ : ∀ r : Fin e, g_Ω (v (b₁ r : ℤ)) = lam ^ (b₁ r) * f_Ω (v (b₁ r : ℤ)))
    (h₂ : ∀ r : Fin e, g_Ω (v (b₂ r : ℤ)) = lam ^ (b₂ r) * f_Ω (v (b₂ r : ℤ))) :
    lam ∈ Set.range (algebraMap ℂ Ω) := by
  classical
  let rowVec : Fin e ⊕ Fin e → (Fin e → ℂ) :=
    Sum.elim (fun r => v (b₁ r : ℤ)) (fun r => v (b₂ r : ℤ))
  let rowExp : Fin e ⊕ Fin e → ℕ := Sum.elim b₁ b₂
  let M : Matrix (Fin e ⊕ Fin e) (Fin e ⊕ Fin e) (Polynomial ℂ) :=
    Matrix.of fun i j =>
      match j with
      | Sum.inl c => Polynomial.C (rowVec i c)
      | Sum.inr c => Polynomial.C (-(rowVec i c)) * Polynomial.X ^ (rowExp i)
  let evHom : Polynomial ℂ →+* Ω := (Polynomial.aeval lam).toRingHom
  let vec : Fin e ⊕ Fin e → Ω :=
    Sum.elim (fun c => g_Ω (Pi.single c 1)) (fun c => f_Ω (Pi.single c 1))
  have hvec_ne : vec ≠ 0 := by
    intro h0
    apply hf_ne
    refine LinearMap.ext fun x => ?_
    have hx : x = ∑ c : Fin e, x c • (Pi.single c (1 : ℂ) : Fin e → ℂ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [map_smul]
    have hc : f_Ω (Pi.single c 1) = 0 := congrFun h0 (Sum.inr c)
    rw [hc, smul_zero]
  have hmulVec : (M.map evHom).mulVec vec = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, Fintype.sum_sum_type]
    have hL : ∑ c : Fin e, evHom (M i (Sum.inl c)) * vec (Sum.inl c) =
        g_Ω (rowVec i) := by
      have hx : rowVec i = ∑ c : Fin e, rowVec i c • (Pi.single c (1 : ℂ) : Fin e → ℂ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      change Polynomial.aeval lam (Polynomial.C (rowVec i c)) * g_Ω (Pi.single c 1) =
        g_Ω (rowVec i c • Pi.single c 1)
      rw [Polynomial.aeval_C, map_smul, Algebra.smul_def]
    have hR : ∑ c : Fin e, evHom (M i (Sum.inr c)) * vec (Sum.inr c) =
        -(lam ^ (rowExp i) * f_Ω (rowVec i)) := by
      have hx : rowVec i = ∑ c : Fin e, rowVec i c • (Pi.single c (1 : ℂ) : Fin e → ℂ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx]
      rw [map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      change Polynomial.aeval lam (Polynomial.C (-(rowVec i c)) * Polynomial.X ^ rowExp i) *
          f_Ω (Pi.single c 1) =
        -(lam ^ rowExp i * f_Ω (rowVec i c • Pi.single c 1))
      rw [map_mul, Polynomial.aeval_C, map_neg, map_pow, Polynomial.aeval_X, map_smul,
        Algebra.smul_def]
      ring
    rw [hL, hR]
    cases i with
    | inl r => simp [rowVec, rowExp, h₁ r]
    | inr r => simp [rowVec, rowExp, h₂ r]
  have hdet_eval : Polynomial.aeval lam M.det = 0 := by
    have hmap_det : Polynomial.aeval lam M.det = (M.map evHom).det :=
      RingHom.map_det evHom M
    rw [hmap_det]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨vec, hvec_ne, hmulVec⟩
  let D_max : ℕ := ∑ r : Fin e, b₂ r
  have hprod_eq : ∀ σ : Equiv.Perm (Fin e ⊕ Fin e),
      (∏ j : Fin e ⊕ Fin e, M (σ j) j) =
        Polynomial.C ((∏ c : Fin e, rowVec (σ (Sum.inl c)) c) *
          (∏ c : Fin e, -(rowVec (σ (Sum.inr c)) c))) *
        Polynomial.X ^ (∑ c : Fin e, rowExp (σ (Sum.inr c))) := by
    intro σ
    rw [Fintype.prod_sum_type]
    have h1 : (∏ c : Fin e, M (σ (Sum.inl c)) (Sum.inl c)) =
        Polynomial.C (∏ c : Fin e, rowVec (σ (Sum.inl c)) c) := by
      simp [M, map_prod]
    have h2 : (∏ c : Fin e, M (σ (Sum.inr c)) (Sum.inr c)) =
        Polynomial.C (∏ c : Fin e, -(rowVec (σ (Sum.inr c)) c)) *
        Polynomial.X ^ (∑ c : Fin e, rowExp (σ (Sum.inr c))) := by
      simp only [M, Matrix.of_apply, Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
    rw [h1, h2, ← mul_assoc, ← map_mul]
  have hdeg_le : ∀ σ : Equiv.Perm (Fin e ⊕ Fin e),
      (∑ c : Fin e, rowExp (σ (Sum.inr c)) = D_max) ↔
      (∀ c : Fin e, (σ (Sum.inr c)).isRight) := by
    intro σ
    let S : Finset (Fin e ⊕ Fin e) := Finset.univ.image fun c : Fin e => σ (Sum.inr c)
    let R_all : Finset (Fin e ⊕ Fin e) := Finset.univ.image Sum.inr
    have hS_card : S.card = e := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inr_injective (σ.injective h)),
        Finset.card_univ, Fintype.card_fin]
    have hR_card : R_all.card = e := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    have hS_sum : ∑ c : Fin e, rowExp (σ (Sum.inr c)) = ∑ y ∈ S, rowExp y :=
      (Finset.sum_image (f := rowExp) (fun a _ b _ h => Sum.inr_injective (σ.injective h))).symm
    have hR_sum : D_max = ∑ y ∈ R_all, rowExp y :=
      (Finset.sum_image (f := rowExp) (fun _ _ _ _ h => Sum.inr_injective h)).symm
    have hcard_diff : (S \ R_all).card = (R_all \ S).card := by
      have h1 := Finset.card_sdiff_add_card_inter S R_all
      have h2 := Finset.card_sdiff_add_card_inter R_all S
      rw [Finset.inter_comm] at h2
      omega
    have hsum_split : (∑ y ∈ S, rowExp y) + (∑ y ∈ R_all \ S, rowExp y) =
        D_max + (∑ y ∈ S \ R_all, rowExp y) := by
      have h1 : (∑ y ∈ S \ (S ∩ R_all), rowExp y) + (∑ y ∈ S ∩ R_all, rowExp y) = ∑ y ∈ S, rowExp y :=
        Finset.sum_sdiff Finset.inter_subset_left
      have h2 : (∑ y ∈ R_all \ (R_all ∩ S), rowExp y) + (∑ y ∈ R_all ∩ S, rowExp y) = ∑ y ∈ R_all, rowExp y :=
        Finset.sum_sdiff Finset.inter_subset_left
      rw [Finset.sdiff_inter_self_left] at h1 h2
      rw [Finset.inter_comm] at h2
      rw [hR_sum]
      linarith
    constructor
    · intro heq
      rw [hS_sum] at heq
      have hdiff_eq : ∑ y ∈ S \ R_all, rowExp y = ∑ y ∈ R_all \ S, rowExp y := by linarith
      have hempty : S \ R_all = ∅ := by
        by_contra hne
        have hne' : (S \ R_all).Nonempty := Finset.nonempty_of_ne_empty hne
        obtain ⟨m, _, hm_min⟩ := Finset.exists_min_image Finset.univ b₂
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, he⟩⟩)
        have hlt_S : ∑ y ∈ S \ R_all, rowExp y < (S \ R_all).card * b₂ m := by
          have h1 : ∑ y ∈ S \ R_all, rowExp y < ∑ _y ∈ S \ R_all, b₂ m := by
            refine Finset.sum_lt_sum_of_nonempty hne' fun y hy => ?_
            have hnotR : y ∉ R_all := (Finset.mem_sdiff.mp hy).2
            cases y with
            | inl r => exact hlt r m
            | inr r => exact False.elim (hnotR (Finset.mem_image_of_mem Sum.inr (Finset.mem_univ r)))
          simpa using h1
        have hge_R : (R_all \ S).card * b₂ m ≤ ∑ y ∈ R_all \ S, rowExp y := by
          have h1 : ∑ _y ∈ R_all \ S, b₂ m ≤ ∑ y ∈ R_all \ S, rowExp y := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hR : y ∈ R_all := (Finset.mem_sdiff.mp hy).1
            rw [Finset.mem_image] at hR
            obtain ⟨r, _, rfl⟩ := hR
            exact hm_min r (Finset.mem_univ r)
          simpa using h1
        rw [hcard_diff] at hlt_S
        omega
      intro c
      have hcS : σ (Sum.inr c) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ c)
      have hcR : σ (Sum.inr c) ∈ R_all := by
        by_contra hnot
        have : σ (Sum.inr c) ∈ S \ R_all := Finset.mem_sdiff.mpr ⟨hcS, hnot⟩
        rw [hempty] at this
        exact Finset.notMem_empty _ this
      rw [Finset.mem_image] at hcR
      obtain ⟨r, _, hr⟩ := hcR
      rw [← hr]; rfl
    · intro hright
      have hSR : S = R_all := by
        refine Finset.eq_of_subset_of_card_le ?_ (by omega)
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨c, _, rfl⟩ := hy
        cases h : σ (Sum.inr c) with
        | inl r => have := hright c; simp [h] at this
        | inr r => exact Finset.mem_image_of_mem Sum.inr (Finset.mem_univ r)
      rw [hS_sum, hSR, ← hR_sum]
  let block (p : Equiv.Perm (Fin e) × Equiv.Perm (Fin e)) : Equiv.Perm (Fin e ⊕ Fin e) :=
    Equiv.Perm.sumCongr p.1 p.2
  have hblock_inj : Function.Injective block := by
    intro ⟨a₁, a₂⟩ ⟨b₁', b₂'⟩ h
    apply Prod.ext
    · ext r
      have h1 : a₁ r = b₁' r := by simpa [block] using Equiv.congr_fun h (Sum.inl r)
      exact congrArg Fin.val h1
    · ext r
      have h2 : a₂ r = b₂' r := by simpa [block] using Equiv.congr_fun h (Sum.inr r)
      exact congrArg Fin.val h2
  have hblock_range : ∀ σ : Equiv.Perm (Fin e ⊕ Fin e),
      (∀ c : Fin e, (σ (Sum.inr c)).isRight) → ∃ p, block p = σ := by
    intro σ hright
    let fR : Fin e → Fin e := fun c => (σ (Sum.inr c)).getRight (hright c)
    have hfR_spec : ∀ c : Fin e, σ (Sum.inr c) = Sum.inr (fR c) := by
      intro c
      cases hval : σ (Sum.inr c) with
      | inl _ => exact absurd (hright c) (by simp [hval])
      | inr r => simp [fR, hval]
    have hfR_inj : Function.Injective fR := fun c₁ c₂ h =>
      Sum.inr_injective (σ.injective (by rw [hfR_spec, hfR_spec, h]))
    have hfR_bij : Function.Bijective fR := ⟨hfR_inj, Finite.surjective_of_injective hfR_inj⟩
    have hleft : ∀ r : Fin e, (σ (Sum.inl r)).isLeft := by
      intro r
      cases hval : σ (Sum.inl r) with
      | inl _ => rfl
      | inr s =>
        obtain ⟨c, hc⟩ := hfR_bij.2 s
        have hsame : σ (Sum.inl r) = σ (Sum.inr c) := by rw [hval, hfR_spec, hc]
        exact absurd (σ.injective hsame) (by simp)
    let fL : Fin e → Fin e := fun r => (σ (Sum.inl r)).getLeft (hleft r)
    have hfL_spec : ∀ r : Fin e, σ (Sum.inl r) = Sum.inl (fL r) := by
      intro r
      cases hval : σ (Sum.inl r) with
      | inr _ => exact absurd (hleft r) (by simp [hval])
      | inl s => simp [fL, hval]
    have hfL_inj : Function.Injective fL := fun r₁ r₂ h =>
      Sum.inl_injective (σ.injective (by rw [hfL_spec, hfL_spec, h]))
    refine ⟨(Equiv.ofBijective fL ⟨hfL_inj, Finite.surjective_of_injective hfL_inj⟩,
      Equiv.ofBijective fR hfR_bij), ?_⟩
    ext x
    cases x with
    | inl r =>
      change Sum.inl (fL r) = σ (Sum.inl r)
      exact (hfL_spec r).symm
    | inr c =>
      change Sum.inr (fR c) = σ (Sum.inr c)
      exact (hfR_spec c).symm
  have hcoeff : M.det.coeff D_max =
      (Matrix.of fun r c => v (b₁ r : ℤ) c).det *
      (Matrix.of fun r c => -(v (b₂ r : ℤ) c)).det := by
    rw [Matrix.det_apply]
    change Polynomial.lcoeff ℂ D_max (∑ σ : Equiv.Perm (Fin e ⊕ Fin e),
      Equiv.Perm.sign σ • ∏ j, M (σ j) j) = _
    rw [map_sum]
    have hterm_coeff : ∀ σ : Equiv.Perm (Fin e ⊕ Fin e),
        Polynomial.lcoeff ℂ D_max (Equiv.Perm.sign σ • ∏ j, M (σ j) j) =
        (Equiv.Perm.sign σ : ℤ) •
          (if D_max = ∑ c : Fin e, rowExp (σ (Sum.inr c)) then
            (∏ c : Fin e, rowVec (σ (Sum.inl c)) c) * (∏ c : Fin e, -(rowVec (σ (Sum.inr c)) c))
          else 0) := by
      intro σ
      rw [Units.smul_def, map_zsmul, Polynomial.lcoeff_apply, hprod_eq, Polynomial.coeff_C_mul_X_pow]
    simp_rw [hterm_coeff]
    let img : Finset (Equiv.Perm (Fin e ⊕ Fin e)) := Finset.univ.image block
    have hzero_out : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin e ⊕ Fin e))), σ ∉ img →
        (Equiv.Perm.sign σ : ℤ) •
          (if D_max = ∑ c : Fin e, rowExp (σ (Sum.inr c)) then
            (∏ c : Fin e, rowVec (σ (Sum.inl c)) c) * (∏ c : Fin e, -(rowVec (σ (Sum.inr c)) c))
          else 0) = 0 := by
      intro σ _ hnot
      have hne : D_max ≠ ∑ c : Fin e, rowExp (σ (Sum.inr c)) := by
        intro heq
        have hright := (hdeg_le σ).mp heq.symm
        obtain ⟨p, hp⟩ := hblock_range σ hright
        exact hnot (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
      simp [hne]
    rw [← Finset.sum_subset (Finset.subset_univ img) hzero_out,
      Finset.sum_image (fun a _ b _ h => hblock_inj h)]
    have hblock_term : ∀ p : Equiv.Perm (Fin e) × Equiv.Perm (Fin e),
        (Equiv.Perm.sign (block p) : ℤ) •
          (if D_max = ∑ c : Fin e, rowExp (block p (Sum.inr c)) then
            (∏ c : Fin e, rowVec (block p (Sum.inl c)) c) *
            (∏ c : Fin e, -(rowVec (block p (Sum.inr c)) c))
          else 0) =
        ((Equiv.Perm.sign p.1 : ℤ) • ∏ c : Fin e, v (b₁ (p.1 c) : ℤ) c) *
        ((Equiv.Perm.sign p.2 : ℤ) • ∏ c : Fin e, -(v (b₂ (p.2 c) : ℤ) c)) := by
      intro ⟨σ₁, σ₂⟩
      have hright : ∀ c : Fin e, (block (σ₁, σ₂) (Sum.inr c)).isRight := fun c => by simp [block]
      have hdeg := ((hdeg_le (block (σ₁, σ₂))).mpr hright).symm
      rw [ite_eq_left_iff.mpr (fun h => absurd hdeg h)]
      have hsign : (Equiv.Perm.sign (block (σ₁, σ₂)) : ℤ) =
          (Equiv.Perm.sign σ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ) := by
        simp [block, Equiv.Perm.sign_sumCongr]
      simp only [hsign, block, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr, rowVec,
        Sum.elim_inl, Sum.elim_inr, zsmul_eq_mul, Int.cast_mul]
      ring
    simp_rw [hblock_term]
    rw [Fintype.sum_prod_type, Matrix.det_apply, Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    simp [Units.smul_def]
  have hdet₂_neg : (Matrix.of fun r c => -(v (b₂ r : ℤ) c)).det ≠ 0 := by
    have hneg : Matrix.of (fun r c => -(v (b₂ r : ℤ) c)) = -(Matrix.of fun r c => v (b₂ r : ℤ) c) := by
      ext r c; simp
    rw [hneg, Matrix.det_neg, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero e (by norm_num)) hdet₂
  have hMdet_ne : M.det ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact mul_ne_zero hdet₁ hdet₂_neg hcoeff.symm
  have hsplits := IsAlgClosed.splits M.det
  have hroot : Polynomial.IsRoot (M.det.map (algebraMap ℂ Ω)) lam := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact hdet_eval
  have hcard_roots : M.det.roots.card = M.det.natDegree :=
    Polynomial.splits_iff_card_roots.mp hsplits
  have hmap_roots : (M.det.map (algebraMap ℂ Ω)).roots =
      M.det.roots.map (algebraMap ℂ Ω) :=
    (Polynomial.roots_map_of_injective_of_card_eq_natDegree (algebraMap ℂ Ω).injective hcard_roots).symm
  have hmem : lam ∈ (M.det.map (algebraMap ℂ Ω)).roots :=
    (Polynomial.mem_roots (Polynomial.map_ne_zero hMdet_ne)).mpr hroot
  rw [hmap_roots, Multiset.mem_map] at hmem
  obtain ⟨μ, _, hμ⟩ := hmem
  exact ⟨μ, hμ⟩

end TwoBlockDeterminant

end BilliardRigidity
