-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BilliardRigidity.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

namespace BilliardRigidity

/-!
# Cyclic Fourier-Bracket Dichotomy (Section 6, Proposition 6.1)

This file proves the algebraic content of Proposition 6.1 (Section 6):

1. `fo_dichotomy_H_not_mem`: the Fourier averaging argument when `H ∉ E`.
2. `fo_dichotomy_H_mem`: the Lie-bracket Jacobi analysis when `H ∈ E`,
   handling both `0 ∉ S` and `0 ∈ S` via a real-linear separating functional on `ℂ`.
-/

/-- Averaging over a prime cycle `ZMod q` kills every nontrivial character `j ↦ ζ ^ (-(j * a)).val`. -/
lemma sum_primitiveRoot_zmod_eq_zero {q : ℕ} [Fact q.Prime] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ q) {a : ZMod q} (ha : a ≠ 0) :
    ∑ j : ZMod q, ζ ^ (-(j * a)).val = 0 := by
  have hq0 : 0 < q := (Fact.out : q.Prime).pos
  have : NeZero q := ⟨hq0.ne'⟩
  have hbij : ∑ j : ZMod q, ζ ^ (-(j * a)).val = ∑ k : ZMod q, ζ ^ k.val := by
    refine Fintype.sum_equiv (Equiv.mulRight₀ (-a) (neg_ne_zero.mpr ha)) _ _ fun j => ?_
    simp [mul_neg]
  rw [hbij]
  have hsum_fin : ∑ k : ZMod q, ζ ^ k.val = ∑ i ∈ Finset.range q, ζ ^ i := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0.ne'
    exact Fin.sum_univ_eq_sum_range (fun i => ζ ^ i) m.succ
  rw [hsum_fin]
  exact hζ.geom_sum_eq_zero (Fact.out : q.Prime).one_lt

/-- **Proposition 6.1 (Branch `H ∉ E`, Section 6):**
If `D a * ζ ^ (-(j * a)).val - c a` is independent of nonzero `a ∈ S` for every `j : ZMod q`
(where `ζ` is a primitive `q`-th root of unity and `q` is prime), then `c a = c b` for all
nonzero `a, b ∈ S`. -/
theorem fo_dichotomy_H_not_mem {q : ℕ} [Fact q.Prime] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q)
    (S : Finset (ZMod q)) (c D : ZMod q → ℂ)
    (hagree : ∀ j : ZMod q, ∀ a ∈ S, a ≠ 0 → ∀ b ∈ S, b ≠ 0 →
      D a * ζ ^ (-(j * a)).val - c a = D b * ζ ^ (-(j * b)).val - c b) :
    ∀ a ∈ S, a ≠ 0 → ∀ b ∈ S, b ≠ 0 → c a = c b := by
  intro a ha ha0 b hb hb0
  have hsum :
      ∑ j : ZMod q, (D a * ζ ^ (-(j * a)).val - c a) =
      ∑ j : ZMod q, (D b * ζ ^ (-(j * b)).val - c b) :=
    Finset.sum_congr rfl fun j _ => hagree j a ha ha0 b hb hb0
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul] at hsum
  rw [sum_primitiveRoot_zmod_eq_zero hζ ha0, sum_primitiveRoot_zmod_eq_zero hζ hb0] at hsum
  simp only [mul_zero, zero_sub, neg_inj] at hsum
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  exact mul_left_cancel₀ hq hsum

/-- Helper: adding a nonzero step `a` in `ZMod q` (`q` prime) reaches every element, so a
step-invariant function on `ZMod q` is constant. -/
private lemma const_of_add_inv_zmod {q : ℕ} [Fact q.Prime] {α : Type*} (f : ZMod q → α)
    {a : ZMod q} (ha : a ≠ 0) (hinv : ∀ x : ZMod q, f (x + a) = f x) (x : ZMod q) :
    f x = f 0 := by
  have hnat : ∀ n : ℕ, f ((n : ZMod q) * a) = f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hinv, ih]
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have : NeZero q := ⟨hq.ne'⟩
  have hx : ((x * a⁻¹).val : ZMod q) * a = x := by
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ha, mul_one]
  rw [← hx]
  exact hnat (x * a⁻¹).val

/-- Case `0 ∉ S` of Proposition 6.1 (`H ∈ E`, Section 6):
all coefficients `c a` for `a ∈ S` are equal. -/
theorem fo_dichotomy_zero_not_mem {q : ℕ} [Fact q.Prime] (B : CyclicBracketData q)
    (h0 : (0 : ZMod q) ∉ B.S) :
    ∀ a ∈ B.S, ∀ b ∈ B.S, B.c a = B.c b := by
  intro a ha b hb
  by_contra hne
  have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
  have hna : -a ∈ B.S := B.symm a ha
  have hca_neg : B.c a = B.c (-a) := B.out_eq a ha (-a) hna (by simpa using h0)
  -- Define G(x) = [x ∈ S ∧ x + a ∈ S] (c a - c x) (c a - c (x + a))
  let G : ZMod q → ℂ := fun x =>
    if x ∈ B.S ∧ x + a ∈ B.S then (B.c a - B.c x) * (B.c a - B.c (x + a)) else 0
  -- From Jacobi on (a, -a, y), G(y - a) = G(y) for all y : ZMod q.
  have hG_inv : ∀ y : ZMod q, G (y + a) = G y := by
    intro y
    -- Apply Jacobi to (a, -a, y + a) when y + a ∈ S; else both sides are 0.
    by_cases hy : y + a ∈ B.S
    · have hsum : a + (-a) + (y + a) ∈ B.S := by simpa using hy
      have hJ := B.jacobi a ha (-a) hna (y + a) hy hsum
      unfold cyclicJacobiCoeff at hJ
      have h1 : (-a) + (y + a) = y := by ring
      have h2 : (y + a) + a = y + a + a := rfl
      have h3 : a + (-a) ∉ B.S := by simpa using h0
      simp only [h1, h3, ↓reduceIte, add_zero] at hJ
      -- hJ : (if y ∈ S then (c(-a) - c(y+a))*(c a - c y) else 0) +
      --      (if y+a+a ∈ S then (c(y+a) - c a)*(c(-a) - c(y+a+a)) else 0) = 0
      rw [← hca_neg] at hJ
      dsimp only [G]
      by_cases hy0 : y ∈ B.S <;> by_cases hy2 : y + a + a ∈ B.S
      · simp only [hy, hy0, hy2, and_self, ↓reduceIte] at hJ ⊢
        linear_combination -hJ
      · simp only [hy, hy0, hy2, and_self, and_false, ↓reduceIte, add_zero] at hJ ⊢
        linear_combination -hJ
      · simp only [hy, hy0, hy2, and_self, false_and, ↓reduceIte, zero_add] at hJ ⊢
        linear_combination -hJ
      · simp [hy, hy0, hy2]
    · dsimp only [G]
      simp [hy]
  have hG0 : G 0 = 0 := by simp [G, h0]
  have hGb : G b = 0 := (const_of_add_inv_zmod G ha0 hG_inv b).trans hG0
  have hab : a + b ∈ B.S := by
    by_contra hnot
    exact hne (B.out_eq a ha b hb hnot)
  have hba : b + a ∈ B.S := by rwa [add_comm]
  have hprod : (B.c a - B.c b) * (B.c a - B.c (b + a)) = 0 := by
    simpa [G, hb, hba] using hGb
  have hcab_a : B.c (a + b) = B.c a := by
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact False.elim (hne (sub_eq_zero.mp h1))
    · rw [add_comm]; exact (sub_eq_zero.mp h2).symm
  -- Symmetrically, swapping a and b gives c (a + b) = c b.
  have hb0 : b ≠ 0 := fun h => h0 (h ▸ hb)
  have hnb : -b ∈ B.S := B.symm b hb
  have hcb_neg : B.c b = B.c (-b) := B.out_eq b hb (-b) hnb (by simpa using h0)
  let G' : ZMod q → ℂ := fun x =>
    if x ∈ B.S ∧ x + b ∈ B.S then (B.c b - B.c x) * (B.c b - B.c (x + b)) else 0
  have hG'_inv : ∀ y : ZMod q, G' (y + b) = G' y := by
    intro y
    by_cases hy : y + b ∈ B.S
    · have hsum : b + (-b) + (y + b) ∈ B.S := by simpa using hy
      have hJ := B.jacobi b hb (-b) hnb (y + b) hy hsum
      unfold cyclicJacobiCoeff at hJ
      have h1 : (-b) + (y + b) = y := by ring
      have h3 : b + (-b) ∉ B.S := by simpa using h0
      simp only [h1, h3, ↓reduceIte, add_zero] at hJ
      rw [← hcb_neg] at hJ
      dsimp only [G']
      by_cases hy0 : y ∈ B.S <;> by_cases hy2 : y + b + b ∈ B.S
      · simp only [hy, hy0, hy2, and_self, ↓reduceIte] at hJ ⊢
        linear_combination -hJ
      · simp only [hy, hy0, hy2, and_self, and_false, ↓reduceIte, add_zero] at hJ ⊢
        linear_combination -hJ
      · simp only [hy, hy0, hy2, and_self, false_and, ↓reduceIte, zero_add] at hJ ⊢
        linear_combination -hJ
      · simp [hy, hy0, hy2]
    · dsimp only [G']
      simp [hy]
  have hG'a : G' a = 0 := (const_of_add_inv_zmod G' hb0 hG'_inv a).trans (by simp [G', h0])
  have hprod' : (B.c b - B.c a) * (B.c b - B.c (a + b)) = 0 := by
    simpa [G', ha, hab] using hG'a
  have hcab_b : B.c (a + b) = B.c b := by
    rcases mul_eq_zero.mp hprod' with h1 | h2
    · exact False.elim (hne (sub_eq_zero.mp h1).symm)
    · exact (sub_eq_zero.mp h2).symm
  exact hne (hcab_a.symm.trans hcab_b)

/-- Existence of a real-linear functional `φ(z) = z.re + t * z.im` that is injective on any
finite subset `T ⊆ ℂ`. -/
private lemma exists_separating_real_linear (T : Finset ℂ) :
    ∃ t : ℝ, Set.InjOn (fun z : ℂ => z.re + t * z.im) (T : Set ℂ) := by
  let bad : Finset ℝ :=
    (T ×ˢ T).image (fun p : ℂ × ℂ => -(p.1.re - p.2.re) / (p.1.im - p.2.im))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun z₁ hz₁ z₂ hz₂ heq => ?_⟩
  by_cases him : z₁.im = z₂.im
  · have hre : z₁.re = z₂.re := by
      dsimp only at heq
      rw [him] at heq
      linarith
    exact Complex.ext hre him
  · exfalso
    have hdiff : z₁.im - z₂.im ≠ 0 := sub_ne_zero.mpr him
    have ht_eq : t = -(z₁.re - z₂.re) / (z₁.im - z₂.im) := by
      dsimp only at heq
      field_simp [hdiff]
      linarith
    apply ht
    rw [ht_eq]
    exact Finset.mem_image.mpr ⟨(z₁, z₂), Finset.mem_product.mpr ⟨hz₁, hz₂⟩, rfl⟩

/-- Case `0 ∈ S` of Proposition 6.1 (`H ∈ E`, Section 6):
either all `c a` for nonzero `a ∈ S` agree, or `S = {0, a, -a}` for some `a ≠ 0` with
`c a - c 0 = -(c (-a) - c 0) ≠ 0`. -/
theorem fo_dichotomy_zero_mem {q : ℕ} [Fact q.Prime] (B : CyclicBracketData q)
    (h0 : (0 : ZMod q) ∈ B.S) :
    (∀ a ∈ B.S, a ≠ 0 → ∀ b ∈ B.S, b ≠ 0 → B.c a = B.c b) ∨
    (∃ a : ZMod q, a ≠ 0 ∧ B.S = {0, a, -a} ∧
      B.c a - B.c 0 = -(B.c (-a) - B.c 0) ∧ B.c a - B.c 0 ≠ 0) := by
  let h : ZMod q → ℂ := fun x => B.c x - B.c 0
  have hh0 : h 0 = 0 := sub_self _
  -- Step 1: If h a ≠ h b, then a + b ∈ S and h (a + b) = h a + h b.
  have hadd : ∀ a ∈ B.S, ∀ b ∈ B.S, h a ≠ h b → a + b ∈ B.S ∧ h (a + b) = h a + h b := by
    intro a ha b hb hne
    have hcab : B.c a ≠ B.c b := fun heq => hne (by simp [h, heq])
    have hab : a + b ∈ B.S := by
      by_contra hnot
      exact hcab (B.out_eq a ha b hb hnot)
    refine ⟨hab, ?_⟩
    have hJ := B.jacobi 0 h0 a ha b hb (by simpa using hab)
    unfold cyclicJacobiCoeff at hJ
    simp only [hab, add_zero, zero_add, ha, hb, ↓reduceIte] at hJ
    have hfac : (h a - h b) * (h a + h b - h (a + b)) = 0 := by
      dsimp only [h]
      linear_combination hJ
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact False.elim (hne (sub_eq_zero.mp h1))
    · exact (sub_eq_zero.mp h2).symm
  -- If all h a = 0 on S, then all c a = c 0, giving the left disjunct.
  by_cases hall0 : ∀ a ∈ B.S, h a = 0
  · left
    intro a ha _ b hb _
    have h1 : B.c a - B.c 0 = 0 := hall0 a ha
    have h2 : B.c b - B.c 0 = 0 := hall0 b hb
    linear_combination h1 - h2
  push Not at hall0
  obtain ⟨a₀, ha₀, hha₀⟩ := hall0
  -- Step 2: No nonzero b ∈ S has h b = 0.
  have hker : ∀ b ∈ B.S, h b = 0 → b = 0 := by
    intro b hb hhb
    by_contra hb0
    have hstep : ∀ k : ℕ, a₀ + (k : ZMod q) * b ∈ B.S ∧ h (a₀ + (k : ZMod q) * b) = h a₀ := by
      intro k
      induction k with
      | zero => simp [ha₀]
      | succ k ih =>
        have hne : h (a₀ + (k : ZMod q) * b) ≠ h b := by rw [ih.2, hhb]; exact hha₀
        have ⟨hmem, heq⟩ := hadd _ ih.1 b hb hne
        refine ⟨?_, ?_⟩
        · convert hmem using 1; push_cast; ring
        · convert heq.trans (by rw [ih.2, hhb, add_zero]) using 2; push_cast; ring
    have hq : 0 < q := (Fact.out : q.Prime).pos
    have : NeZero q := ⟨hq.ne'⟩
    let k : ℕ := ((-a₀) * b⁻¹).val
    have hk_eq : a₀ + (k : ZMod q) * b = 0 := by
      simp only [k, ZMod.natCast_zmod_val]
      rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one, add_neg_cancel]
    have hcontra := (hstep k).2
    rw [hk_eq, hh0] at hcontra
    exact hha₀ hcontra.symm
  -- Step 3: Separating real-linear functional φ(z) = z.re + t * z.im on T = image h S.
  obtain ⟨t, ht_inj⟩ := exists_separating_real_linear (B.S.image h)
  let φ : ℂ → ℝ := fun z => z.re + t * z.im
  have hφ_add : ∀ z₁ z₂ : ℂ, φ (z₁ + z₂) = φ z₁ + φ z₂ := by
    intro z₁ z₂; dsimp only [φ]; simp; ring
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hφ_inj : ∀ x ∈ B.S, ∀ y ∈ B.S, φ (h x) = φ (h y) → h x = h y := by
    intro x hx y hy heq
    exact ht_inj (Finset.mem_image_of_mem h hx) (Finset.mem_image_of_mem h hy) heq
  -- Maximum and minimum of φ ∘ h on S.
  have hS_ne : B.S.Nonempty := ⟨0, h0⟩
  obtain ⟨m, hmS, hm_max⟩ := B.S.exists_max_image (fun x => φ (h x)) hS_ne
  obtain ⟨n, hnS, hn_min⟩ := B.S.exists_min_image (fun x => φ (h x)) hS_ne
  -- All positive-image elements agree with h m.
  have hpos_eq : ∀ x ∈ B.S, 0 < φ (h x) → h x = h m := by
    intro x hx hpx
    by_contra hne
    have ⟨hmx, hheq⟩ := hadd m hmS x hx (Ne.symm hne)
    have hgt : φ (h m) < φ (h (m + x)) := by
      rw [hheq, hφ_add]; linarith
    exact not_lt_of_ge (hm_max (m + x) hmx) hgt
  -- All negative-image elements agree with h n.
  have hneg_eq : ∀ y ∈ B.S, φ (h y) < 0 → h y = h n := by
    intro y hy hny
    by_contra hne
    have ⟨hny_mem, hheq⟩ := hadd n hnS y hy (Ne.symm hne)
    have hlt : φ (h (n + y)) < φ (h n) := by
      rw [hheq, hφ_add]; linarith
    exact not_lt_of_ge (hn_min (n + y) hny_mem) hlt
  -- Every nonzero x ∈ S has φ (h x) ≠ 0.
  have hφ_ne_zero : ∀ x ∈ B.S, x ≠ 0 → φ (h x) ≠ 0 := by
    intro x hx hx0 hzero
    have hxeq : h x = 0 := by
      rw [← hh0]
      exact hφ_inj x hx 0 h0 (by rw [hzero, hh0, hφ_zero])
    exact hx0 (hker x hx hxeq)
  -- Check whether both positive and negative values occur.
  by_cases hboth : (0 < φ (h m)) ∧ (φ (h n) < 0)
  · right
    obtain ⟨hm_pos, hn_neg⟩ := hboth
    -- For any positive x and negative y, x + y = 0 and h x + h y = 0.
    have hpair : ∀ x ∈ B.S, 0 < φ (h x) → ∀ y ∈ B.S, φ (h y) < 0 →
        y = -x ∧ h x + h y = 0 := by
      intro x hx hpx y hy hny
      have hxm : h x = h m := hpos_eq x hx hpx
      have hyn : h y = h n := hneg_eq y hy hny
      have hne : h x ≠ h y := fun heq => by linarith [congrArg φ heq]
      have ⟨hxy_mem, hheq⟩ := hadd x hx y hy hne
      have hbetween_hi : φ (h (x + y)) < φ (h m) := by
        rw [hheq, hφ_add, hxm]; linarith
      have hbetween_lo : φ (h n) < φ (h (x + y)) := by
        rw [hheq, hφ_add, hyn]; linarith
      have hxy0 : x + y = 0 := by
        by_contra hne0
        rcases lt_or_gt_of_ne (hφ_ne_zero (x + y) hxy_mem hne0) with hlt | hgt
        · exact hbetween_lo.ne (congrArg φ (hneg_eq (x + y) hxy_mem hlt)).symm
        · exact hbetween_hi.ne (congrArg φ (hpos_eq (x + y) hxy_mem hgt))
      refine ⟨eq_neg_of_add_eq_zero_right hxy0, ?_⟩
      rw [← hheq, hxy0, hh0]
    have hm0 : m ≠ 0 := fun h0' => by simp [h0', hh0, hφ_zero] at hm_pos
    have ⟨hnm, hmn_sum⟩ := hpair m hmS hm_pos n hnS hn_neg
    refine ⟨m, hm0, ?_, ?_, ?_⟩
    · ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · rcases lt_or_gt_of_ne (hφ_ne_zero x hx hx0) with hlt | hgt
          · right; right
            exact (hpair m hmS hm_pos x hx hlt).1
          · right; left
            have h1 := (hpair x hx hgt n hnS hn_neg).1
            rw [hnm] at h1
            exact neg_inj.mp h1.symm
      · rintro (rfl | rfl | rfl)
        · exact h0
        · exact hmS
        · exact B.symm m hmS
    · rw [← hnm]
      exact eq_neg_of_add_eq_zero_left hmn_sum
    · intro hzero
      have : φ (h m) = 0 := by rw [show h m = 0 from hzero, hφ_zero]
      linarith
  · left
    -- Either all nonzero elements are positive (so h = h m) or all are negative (so h = h n).
    rw [not_and_or, not_lt, not_lt] at hboth
    intro a ha ha0 b hb hb0
    have hha_eq_hb : h a = h b := by
      rcases hboth with hno_pos | hno_neg
      · have hna : φ (h a) < 0 := lt_of_le_of_ne ((hm_max a ha).trans hno_pos) (hφ_ne_zero a ha ha0)
        have hnb : φ (h b) < 0 := lt_of_le_of_ne ((hm_max b hb).trans hno_pos) (hφ_ne_zero b hb hb0)
        exact (hneg_eq a ha hna).trans (hneg_eq b hb hnb).symm
      · have hpa : 0 < φ (h a) := lt_of_le_of_ne (hno_neg.trans (hn_min a ha)) (Ne.symm (hφ_ne_zero a ha ha0))
        have hpb : 0 < φ (h b) := lt_of_le_of_ne (hno_neg.trans (hn_min b hb)) (Ne.symm (hφ_ne_zero b hb hb0))
        exact (hpos_eq a ha hpa).trans (hpos_eq b hb hpb).symm
    dsimp only [h] at hha_eq_hb
    linear_combination hha_eq_hb

/-- **Proposition 6.1 (Complete `H ∈ E` Dichotomy, Section 6):**
For any cyclic Fourier-bracket data `B` on a prime cycle `ZMod q`, either:
1. All nonzero-index constants `B.c a` (`a ∈ B.S`, `a ≠ 0`) are equal (the common-form case
   (Equation (6.2))), or
2. `0 ∈ B.S` and `B.S = {0, a, -a}` for some `a ≠ 0` with `c a - c 0 = -(c (-a) - c 0) ≠ 0`
   (the three-frequency case, Equation (6.3)). -/
theorem fo_dichotomy_H_mem {q : ℕ} [Fact q.Prime] (B : CyclicBracketData q) :
    (∀ a ∈ B.S, a ≠ 0 → ∀ b ∈ B.S, b ≠ 0 → B.c a = B.c b) ∨
    (0 ∈ B.S ∧ ∃ a : ZMod q, a ≠ 0 ∧ B.S = {0, a, -a} ∧
      B.c a - B.c 0 = -(B.c (-a) - B.c 0) ∧ B.c a - B.c 0 ≠ 0) := by
  by_cases h0 : (0 : ZMod q) ∈ B.S
  · rcases fo_dichotomy_zero_mem B h0 with hleft | hright
    · exact Or.inl hleft
    · exact Or.inr ⟨h0, hright⟩
  · exact Or.inl fun a ha _ b hb _ => fo_dichotomy_zero_not_mem B h0 a ha b hb

end BilliardRigidity
