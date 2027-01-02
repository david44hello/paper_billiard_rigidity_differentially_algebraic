-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BilliardRigidity.Defs
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Tactic.Group
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

open scoped Pointwise

namespace BilliardRigidity

/-!
# Compact Open Subnormal Subgroups (Section 10.2, Lemma 10.3)

This file proves Lemma 10.3 (Section 10.2): in a Hausdorff topological group, finitely many compact open subnormal
subgroups, together with any one compact subgroup, generate a compact subgroup.
-/

section Helpers

variable {G : Type*} [Group G]

/-- The conjugate subgroup `g H g⁻¹` as a `Subgroup G`. -/
def conjSubgroup (g : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

@[simp]
lemma mem_conjSubgroup {g : G} {H : Subgroup G} {x : G} :
    x ∈ conjSubgroup g H ↔ g⁻¹ * x * g ∈ H := by
  simp only [conjSubgroup, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro hx
    refine ⟨g⁻¹ * x * g, hx, ?_⟩
    group

lemma conjSubgroup_coe (g : G) (H : Subgroup G) :
    (conjSubgroup g H : Set G) = (fun x => g * x * g⁻¹) '' (H : Set G) := by
  ext x
  simp [conjSubgroup]

lemma conjSubgroup_one (H : Subgroup G) : conjSubgroup (1 : G) H = H := by
  ext x; simp

lemma conjSubgroup_mul (g₁ g₂ : G) (H : Subgroup G) :
    conjSubgroup (g₁ * g₂) H = conjSubgroup g₁ (conjSubgroup g₂ H) := by
  ext x
  simp [mul_assoc]

lemma conjSubgroup_eq_self_of_mem {H : Subgroup G} {h : G} (hh : h ∈ H) :
    conjSubgroup h H = H := by
  ext x
  simp only [mem_conjSubgroup]
  constructor
  · intro hx
    have : h * (h⁻¹ * x * h) * h⁻¹ ∈ H := H.mul_mem (H.mul_mem hh hx) (H.inv_mem hh)
    simpa [mul_assoc] using this
  · intro hx
    exact H.mul_mem (H.mul_mem (H.inv_mem hh) hx) hh

lemma isSubnormalIn_le {H K : Subgroup G} {d : ℕ} (h : IsSubnormalIn H K d) : H ≤ K := by
  induction h with
  | refl => exact le_rfl
  | step hHM hMK _ _ => exact hHM.trans hMK

lemma isSubnormalIn_zero_iff {H K : Subgroup G} : IsSubnormalIn H K 0 ↔ H = K := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact IsSubnormalIn.refl H 0

lemma isSubnormalIn_mono_defect {H K : Subgroup G} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : IsSubnormalIn H K d₁) : IsSubnormalIn H K d₂ := by
  induction h generalizing d₂ with
  | refl _ => exact IsSubnormalIn.refl _ d₂
  | step hHM hMK hnorm hsub ih =>
    obtain ⟨d₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d₂ ≠ 0)
    exact IsSubnormalIn.step hHM hMK hnorm (ih (Nat.succ_le_succ_iff.mp hd))

lemma isSubnormalIn_conj (g : G) {H K : Subgroup G} {d : ℕ} (h : IsSubnormalIn H K d) :
    IsSubnormalIn (conjSubgroup g H) (conjSubgroup g K) d := by
  induction h with
  | refl _ => exact IsSubnormalIn.refl _ _
  | step hHM hMK hnorm hsub ih =>
    refine IsSubnormalIn.step ?_ ?_ ?_ ih
    · intro x hx
      rw [mem_conjSubgroup] at hx ⊢
      exact hHM hx
    · intro x hx
      rw [mem_conjSubgroup] at hx ⊢
      exact hMK hx
    · intro x hx m hm
      rw [mem_conjSubgroup] at hx hm ⊢
      have := hnorm (g⁻¹ * x * g) hx (g⁻¹ * m * g) hm
      simpa [mul_assoc] using this

/-- If `V` normalizes `N`, then the join `N ⊔ V` has underlying set `N * V`. -/
lemma sup_coe_eq_mul_of_normalizes {N V : Subgroup G}
    (hnorm : ∀ v ∈ V, ∀ n ∈ N, v * n * v⁻¹ ∈ N) :
    ((N ⊔ V : Subgroup G) : Set G) = (N : Set G) * (V : Set G) := by
  ext x
  constructor
  · intro hx
    let NV : Subgroup G :=
      { carrier := (N : Set G) * (V : Set G)
        mul_mem' := by
          rintro _ _ ⟨n₁, hn₁, v₁, hv₁, rfl⟩ ⟨n₂, hn₂, v₂, hv₂, rfl⟩
          refine ⟨n₁ * (v₁ * n₂ * v₁⁻¹), N.mul_mem hn₁ (hnorm v₁ hv₁ n₂ hn₂),
            v₁ * v₂, V.mul_mem hv₁ hv₂, ?_⟩
          group
        one_mem' := ⟨1, N.one_mem, 1, V.one_mem, one_mul 1⟩
        inv_mem' := by
          rintro _ ⟨n, hn, v, hv, rfl⟩
          refine ⟨v⁻¹ * n⁻¹ * v, ?_, v⁻¹, V.inv_mem hv, ?_⟩
          · have := hnorm v⁻¹ (V.inv_mem hv) n⁻¹ (N.inv_mem hn)
            simpa using this
          · group }
    have hle : N ⊔ V ≤ NV := sup_le
      (fun n hn => ⟨n, hn, 1, V.one_mem, mul_one n⟩)
      (fun v hv => ⟨1, N.one_mem, v, hv, one_mul v⟩)
    exact hle hx
  · rintro ⟨n, hn, v, hv, rfl⟩
    exact (N ⊔ V).mul_mem ((le_sup_left : N ≤ N ⊔ V) hn) ((le_sup_right : V ≤ N ⊔ V) hv)

end Helpers

section Topological

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma isCompact_conjSubgroup (g : G) {H : Subgroup G} (hH : IsCompact (H : Set G)) :
    IsCompact (conjSubgroup g H : Set G) := by
  rw [conjSubgroup_coe]
  exact hH.image ((continuous_const.mul continuous_id).mul continuous_const)

lemma isOpen_conjSubgroup (g : G) {H : Subgroup G} (hH : IsOpen (H : Set G)) :
    IsOpen (conjSubgroup g H : Set G) := by
  have hpre : (conjSubgroup g H : Set G) = (fun x => g⁻¹ * x * g) ⁻¹' (H : Set G) := by
    ext x; simp
  rw [hpre]
  exact hH.preimage ((continuous_const.mul continuous_id).mul continuous_const)

/-- If `N` and `V` are compact subgroups and `V` normalizes `N`, then `N ⊔ V` is compact. -/
lemma isCompact_sup_of_normalizes {N V : Subgroup G}
    (hN : IsCompact (N : Set G)) (hV : IsCompact (V : Set G))
    (hnorm : ∀ v ∈ V, ∀ n ∈ N, v * n * v⁻¹ ∈ N) :
    IsCompact ((N ⊔ V : Subgroup G) : Set G) := by
  rw [sup_coe_eq_mul_of_normalizes hnorm]
  exact hN.mul hV

/-- If `V` is compact and `H` is open, then `{v H v⁻¹ | v ∈ V}` is finite. -/
lemma finite_conjSubgroups_of_compact_open {V H : Subgroup G}
    (hV : IsCompact (V : Set G)) (hH : IsOpen (H : Set G)) :
    Set.Finite (Set.image (fun v : G => conjSubgroup v H) (V : Set G)) := by
  have hcov : (V : Set G) ⊆ ⋃ v ∈ (V : Set G), (fun x => v⁻¹ * x) ⁻¹' (H : Set G) := by
    intro v hv
    exact Set.mem_biUnion hv (by simp [H.one_mem])
  have hopen : ∀ v ∈ (V : Set G), IsOpen ((fun x => v⁻¹ * x) ⁻¹' (H : Set G)) := fun v _ =>
    hH.preimage (continuous_const.mul continuous_id)
  obtain ⟨t, htV, ht_fin, htcov⟩ := hV.elim_finite_subcover_image hopen hcov
  refine (ht_fin.image (fun v => conjSubgroup v H)).subset ?_
  rintro K ⟨v, hvV, rfl⟩
  have hv_mem := htcov hvV
  rw [Set.mem_iUnion₂] at hv_mem
  obtain ⟨u, hu_t, hvu⟩ := hv_mem
  refine ⟨u, hu_t, ?_⟩
  have hmemH : u⁻¹ * v ∈ H := hvu
  have hv_eq : v = u * (u⁻¹ * v) := by group
  dsimp only
  rw [hv_eq, conjSubgroup_mul, conjSubgroup_eq_self_of_mem hmemH]

/-- Core induction for Lemma 10.3: for any ambient subgroup `A`, any defect `d`,
and any finite set `F` of compact open subgroups each subnormal in `A` of defect `≤ d`,
the subgroup `⨆ H ∈ F, H` is compact. -/
lemma isCompact_iSup_subnormal_in :
    ∀ (d : ℕ) (A : Subgroup G) (F : Finset (Subgroup G)),
      (∀ H ∈ F, IsCompact (H : Set G) ∧ IsOpen (H : Set G) ∧ IsSubnormalIn H A d) →
      IsCompact ((⨆ H ∈ F, H : Subgroup G) : Set G) := by
  classical
  intro d
  induction d with
  | zero =>
    intro A F hF
    by_cases hne : F.Nonempty
    · obtain ⟨H₀, hH₀⟩ := hne
      have hH₀_eq : H₀ = A := isSubnormalIn_zero_iff.mp (hF H₀ hH₀).2.2
      have hsup : (⨆ H ∈ F, H : Subgroup G) = H₀ := by
        apply le_antisymm
        · refine iSup₂_le fun H hH => ?_
          rw [isSubnormalIn_zero_iff.mp (hF H hH).2.2, ← hH₀_eq]
        · exact le_biSup (fun H => H) hH₀
      rw [hsup]
      exact (hF H₀ hH₀).1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  | succ d ih_d =>
    intro A F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert H F' hHF' ih_F =>
      intro hF
      have hH := hF H (Finset.mem_insert_self H F')
      have hF' : ∀ K ∈ F', IsCompact (K : Set G) ∧ IsOpen (K : Set G) ∧
          IsSubnormalIn K A (d + 1) :=
        fun K hK => hF K (Finset.mem_insert_of_mem hK)
      let V : Subgroup G := ⨆ K ∈ F', K
      have hV_compact : IsCompact (V : Set G) := ih_F hF'
      have hV_le_A : V ≤ A := iSup₂_le fun K hK => isSubnormalIn_le (hF' K hK).2.2
      have hH_decomp :
          H = A ∨ ∃ M : Subgroup G, H ≤ M ∧ M ≤ A ∧
            (∀ g ∈ A, ∀ m ∈ M, g * m * g⁻¹ ∈ M) ∧ IsSubnormalIn H M d := by
        cases hH.2.2 with
        | refl => exact Or.inl rfl
        | @step M _ _ hHM hMA hnormM hsubM => exact Or.inr ⟨M, hHM, hMA, hnormM, hsubM⟩
      rcases hH_decomp with rfl | ⟨M, hHM, hMA, hnormM, hsubM⟩
      · have hsup : (⨆ K ∈ insert H F', K : Subgroup G) = H := by
          rw [Finset.iSup_insert]
          exact sup_eq_left.mpr hV_le_A
        rw [hsup]
        exact hH.1
      · have hfin := finite_conjSubgroups_of_compact_open hV_compact hH.2.1
        let C : Finset (Subgroup G) := hfin.toFinset
        have hC_prop : ∀ K ∈ C, IsCompact (K : Set G) ∧ IsOpen (K : Set G) ∧
            IsSubnormalIn K M d := by
          intro K hK
          rw [Set.Finite.mem_toFinset] at hK
          obtain ⟨v, hvV, rfl⟩ := hK
          have hvA : v ∈ A := hV_le_A hvV
          have hconjM : conjSubgroup v M = M := by
            ext x
            simp only [mem_conjSubgroup]
            constructor
            · intro hx
              have := hnormM v hvA (v⁻¹ * x * v) hx
              simpa [mul_assoc] using this
            · intro hx
              have := hnormM v⁻¹ (A.inv_mem hvA) x hx
              simpa [mul_assoc] using this
          refine ⟨isCompact_conjSubgroup v hH.1, isOpen_conjSubgroup v hH.2.1, ?_⟩
          rw [← hconjM]
          exact isSubnormalIn_conj v hsubM
        let N : Subgroup G := ⨆ K ∈ C, K
        have hN_compact : IsCompact (N : Set G) := ih_d M C hC_prop
        have hV_norm_N : ∀ v ∈ V, ∀ n ∈ N, v * n * v⁻¹ ∈ N := by
          intro v hv n hn
          have hgen : ∀ K ∈ C, conjSubgroup v K ≤ N := by
            intro K hK
            rw [Set.Finite.mem_toFinset] at hK
            obtain ⟨u, huV, rfl⟩ := hK
            rw [← conjSubgroup_mul]
            have hmemC : conjSubgroup (v * u) H ∈ C :=
              (Set.Finite.mem_toFinset hfin).mpr ⟨v * u, V.mul_mem hv huV, rfl⟩
            exact le_biSup (fun K => K) hmemC
          have hinv_le : N ≤ conjSubgroup v⁻¹ N := by
            refine iSup₂_le fun K hK => ?_
            intro y hy
            rw [mem_conjSubgroup, inv_inv]
            exact hgen K hK (by rw [mem_conjSubgroup]; simpa [mul_assoc] using hy)
          have := hinv_le hn
          rw [mem_conjSubgroup, inv_inv] at this
          simpa [mul_assoc] using this
        have hH_le_N : H ≤ N := by
          have hmemC : H ∈ C := by
            rw [Set.Finite.mem_toFinset]
            exact ⟨1, V.one_mem, conjSubgroup_one H⟩
          exact le_biSup (fun K => K) hmemC
        have hN_le_HV : N ≤ H ⊔ V := by
          refine iSup₂_le fun K hK => ?_
          rw [Set.Finite.mem_toFinset] at hK
          obtain ⟨v, hvV, rfl⟩ := hK
          intro x hx
          rw [mem_conjSubgroup] at hx
          have hx_eq : x = v * (v⁻¹ * x * v) * v⁻¹ := by group
          rw [hx_eq]
          exact (H ⊔ V).mul_mem
            ((H ⊔ V).mul_mem ((le_sup_right : V ≤ H ⊔ V) hvV) ((le_sup_left : H ≤ H ⊔ V) hx))
            ((le_sup_right : V ≤ H ⊔ V) (V.inv_mem hvV))
        have hsup_eq : (⨆ K ∈ insert H F', K : Subgroup G) = N ⊔ V := by
          rw [Finset.iSup_insert]
          exact le_antisymm (sup_le (hH_le_N.trans le_sup_left) le_sup_right)
            (sup_le hN_le_HV le_sup_right)
        rw [hsup_eq]
        exact isCompact_sup_of_normalizes hN_compact hV_compact hV_norm_N

/-- **Lemma 10.3 (Section 10.2):**
In a Hausdorff topological group `G`, finitely many compact open subnormal subgroups
`H ∈ F` together with any one compact subgroup `P` generate a compact subgroup
`(⨆ H ∈ F, H) ⊔ P`. -/
theorem fv_lem_compact [T2Space G] (F : Finset (Subgroup G)) (P : Subgroup G)
    (hF : ∀ H ∈ F, IsCompact (H : Set G) ∧ IsOpen (H : Set G) ∧ ∃ d : ℕ, IsSubnormalOfDefect H d)
    (hP : IsCompact (P : Set G)) :
    IsCompact (((⨆ H ∈ F, H) ⊔ P : Subgroup G) : Set G) := by
  classical
  choose d_of hd_of using fun (H : {H // H ∈ F}) => (hF H.1 H.2).2.2
  let d : ℕ := F.attach.sup d_of
  have hF_d : ∀ H ∈ F, IsCompact (H : Set G) ∧ IsOpen (H : Set G) ∧ IsSubnormalIn H ⊤ d := by
    intro H hH
    refine ⟨(hF H hH).1, (hF H hH).2.1, ?_⟩
    exact isSubnormalIn_mono_defect (Finset.le_sup (f := d_of) (Finset.mem_attach F ⟨H, hH⟩))
      (hd_of ⟨H, hH⟩)
  have hfin_each : ∀ H ∈ F, Set.Finite (Set.image (fun p : G => conjSubgroup p H) (P : Set G)) :=
    fun H hH => finite_conjSubgroups_of_compact_open hP (hF_d H hH).2.1
  let F_P : Finset (Subgroup G) :=
    F.attach.biUnion fun H => (hfin_each H.1 H.2).toFinset
  have hFP_prop : ∀ K ∈ F_P, IsCompact (K : Set G) ∧ IsOpen (K : Set G) ∧ IsSubnormalIn K ⊤ d := by
    intro K hK
    simp only [F_P, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hK
    obtain ⟨H, hH, hK_mem⟩ := hK
    rw [Set.Finite.mem_toFinset] at hK_mem
    obtain ⟨p, _, rfl⟩ := hK_mem
    have hconjTop : conjSubgroup p (⊤ : Subgroup G) = ⊤ := by ext x; simp
    refine ⟨isCompact_conjSubgroup p (hF_d H hH).1, isOpen_conjSubgroup p (hF_d H hH).2.1, ?_⟩
    rw [← hconjTop]
    exact isSubnormalIn_conj p (hF_d H hH).2.2
  let N : Subgroup G := ⨆ K ∈ F_P, K
  have hN_compact : IsCompact (N : Set G) := isCompact_iSup_subnormal_in d ⊤ F_P hFP_prop
  have hP_norm_N : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N := by
    intro p hp n hn
    have hgen : ∀ K ∈ F_P, conjSubgroup p K ≤ N := by
      intro K hK
      simp only [F_P, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hK
      obtain ⟨H, hH, hK_mem⟩ := hK
      rw [Set.Finite.mem_toFinset] at hK_mem
      obtain ⟨u, huP, rfl⟩ := hK_mem
      rw [← conjSubgroup_mul]
      have hmem : conjSubgroup (p * u) H ∈ F_P := by
        simp only [F_P, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨H, hH, (Set.Finite.mem_toFinset (hfin_each H hH)).mpr ⟨p * u, P.mul_mem hp huP, rfl⟩⟩
      exact le_biSup (fun K => K) hmem
    have hinv_le : N ≤ conjSubgroup p⁻¹ N := by
      refine iSup₂_le fun K hK => ?_
      intro y hy
      rw [mem_conjSubgroup, inv_inv]
      exact hgen K hK (by rw [mem_conjSubgroup]; simpa [mul_assoc] using hy)
    have := hinv_le hn
    rw [mem_conjSubgroup, inv_inv] at this
    simpa [mul_assoc] using this
  have hF_le_N : (⨆ H ∈ F, H) ≤ N := by
    refine iSup₂_le fun H hH => ?_
    have hmem : H ∈ F_P := by
      simp only [F_P, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨H, hH, (Set.Finite.mem_toFinset (hfin_each H hH)).mpr ⟨1, P.one_mem, conjSubgroup_one H⟩⟩
    exact le_biSup (fun K => K) hmem
  have hN_le : N ≤ (⨆ H ∈ F, H) ⊔ P := by
    refine iSup₂_le fun K hK => ?_
    simp only [F_P, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hK
    obtain ⟨H, hH, hK_mem⟩ := hK
    rw [Set.Finite.mem_toFinset] at hK_mem
    obtain ⟨p, hpP, rfl⟩ := hK_mem
    intro x hx
    rw [mem_conjSubgroup] at hx
    have hx_eq : x = p * (p⁻¹ * x * p) * p⁻¹ := by group
    rw [hx_eq]
    exact ((⨆ H ∈ F, H) ⊔ P).mul_mem
      (((⨆ H ∈ F, H) ⊔ P).mul_mem ((le_sup_right : P ≤ (⨆ H ∈ F, H) ⊔ P) hpP)
        ((le_sup_left : (⨆ H ∈ F, H) ≤ (⨆ H ∈ F, H) ⊔ P) (le_biSup (fun H => H) hH hx)))
      ((le_sup_right : P ≤ (⨆ H ∈ F, H) ⊔ P) (P.inv_mem hpP))
  have hsup_eq : ((⨆ H ∈ F, H) ⊔ P : Subgroup G) = N ⊔ P :=
    le_antisymm (sup_le (hF_le_N.trans le_sup_left) le_sup_right) (sup_le hN_le le_sup_right)
  rw [hsup_eq]
  exact isCompact_sup_of_normalizes hN_compact hP hP_norm_N

end Topological

end BilliardRigidity
