-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BilliardRigidity.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

namespace BilliardRigidity

/-!
# Compactness and Factorial Rational-Grid Refinement
# (Section 21, Lemma 21.1, Part 1)

Given a simultaneous solution `(X_k, U_{m,j})` of the bilinear vanishing equations
`B_{m,l}(v_1 ⋯ v_m)(w) = 0` (`v_i ∈ X_{k_i}`, `w ∈ U_{m, l + ∑ k_i}`), this file:
1. Models lines by unit vectors in the compact sphere `S = {v : Fin N → ℂ | ‖v‖ = 1}`.
2. Selects a simultaneous solution minimizing the dimension `e = finrank ℂ (span (range x))`.
3. Uses Tychonoff compactness of the closure of rational translates of `(x, u)` to extract a
   single finite set `F : Finset ℚ` spanning `E` at every translate `b ∈ ℚ`.
4. Clears denominators (`D = ∏ k ∈ F, k.den`), sets `M = D * e!`, and produces an integer-indexed
   family `v : ℤ → (Fin e → ℂ)` of nonzero vectors spanning `ℂ^e` on a finite set `S₀ ⊆ e! * ℤ`
   at every shift `j : ℤ`.
-/

/-- The unit sphere in `Fin N → ℂ` (with the standard sup norm), which is compact. -/
abbrev UnitSphere (N : ℕ) := {v : Fin N → ℂ // ‖v‖ = 1}

instance instCompactSpaceUnitSphere (N : ℕ) : CompactSpace (UnitSphere N) := by
  have h : IsCompact (Metric.sphere (0 : Fin N → ℂ) 1) := isCompact_sphere 0 1
  have heq : {v : Fin N → ℂ | ‖v‖ = 1} = Metric.sphere (0 : Fin N → ℂ) 1 := by
    ext v; simp
  rw [← heq] at h
  exact isCompact_iff_compactSpace.mp h

/-- Positive natural numbers `{m : ℕ // 1 ≤ m}`. -/
abbrev PosNat := {m : ℕ // 1 ≤ m}

/-- The compact product space of all unit-vector line families `(x_k)_{k ∈ ℚ}` and
`(u_{m,j})_{m ≥ 1, j ∈ ℚ}`. -/
abbrev LineFamily (N : ℕ) :=
  (ℚ → UnitSphere N) × (PosNat → ℚ → UnitSphere N)

/-- A family `(x, u)` satisfies the simultaneous bilinear vanishing condition of Lemma 21.1
for `B`. -/
def IsGridSolution {N : ℕ}
    (B : (m : ℕ) → 1 ≤ m → ℤ → SymPoly N →ₗ[ℂ] ((Fin N → ℂ) →ₗ[ℂ] ℂ))
    (p : LineFamily N) : Prop :=
  ∀ (m : PosNat) (l : ℤ) (k : Fin m.1 → ℚ),
    B m.1 m.2 l (∏ i : Fin m.1, symLinear N (p.1 (k i)).1)
      (p.2 m ((l : ℚ) + ∑ i : Fin m.1, k i)).1 = 0

/-- Translate a line family by `b ∈ ℚ`: `(x, u) ↦ (k ↦ x (k + b), (m, j) ↦ u m (j + m * b))`. -/
def shiftLineFamily {N : ℕ} (b : ℚ) (p : LineFamily N) : LineFamily N :=
  (fun k => p.1 (k + b), fun m j => p.2 m (j + (m.1 : ℚ) * b))

lemma isGridSolution_shift {N : ℕ}
    (B : (m : ℕ) → 1 ≤ m → ℤ → SymPoly N →ₗ[ℂ] ((Fin N → ℂ) →ₗ[ℂ] ℂ))
    {p : LineFamily N} (hp : IsGridSolution B p) (b : ℚ) :
    IsGridSolution B (shiftLineFamily b p) := by
  intro m l k
  have h := hp m l (fun i => k i + b)
  have hsum :
      (l : ℚ) + ∑ i : Fin m.1, (k i + b) = ((l : ℚ) + ∑ i : Fin m.1, k i) + (m.1 : ℚ) * b := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simpa only [shiftLineFamily, hsum] using h

private lemma cont_finset_sum {ι X : Type} [TopologicalSpace X] (s : Finset ι) {g : ι → X → ℂ}
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma cont_finset_prod {ι X : Type} [TopologicalSpace X] (s : Finset ι) {g : ι → X → ℂ}
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x => ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-- Evaluating a `ℂ`-linear map `T : SymPoly N →ₗ[ℂ] ((Fin N → ℂ) →ₗ[ℂ] ℂ)` on a product of
`m` linear forms and a vector `w` is continuous in the `(m + 1)` vectors in `ℂ^N`. -/
private lemma continuous_bilinear_eval {N m : ℕ}
    (T : SymPoly N →ₗ[ℂ] ((Fin N → ℂ) →ₗ[ℂ] ℂ)) :
    Continuous (fun pair : (Fin m → (Fin N → ℂ)) × (Fin N → ℂ) =>
      T (∏ i : Fin m, symLinear N (pair.1 i)) pair.2) := by
  have hexpand : ∀ (v : Fin m → (Fin N → ℂ)) (w : Fin N → ℂ),
      T (∏ i : Fin m, symLinear N (v i)) w =
        ∑ f : Fin m → Fin N, ∑ s : Fin N,
          ((∏ i : Fin m, v i (f i)) * w s) *
            T (∏ i : Fin m, MvPolynomial.X (f i)) (Pi.single s 1) := by
    intro v w
    have hprod : (∏ i : Fin m, symLinear N (v i)) =
        ∑ f : Fin m → Fin N,
          (∏ i : Fin m, v i (f i)) • (∏ i : Fin m, (MvPolynomial.X (f i) : SymPoly N)) := by
      have hlin : ∀ i : Fin m, symLinear N (v i) =
          ∑ r : Fin N, MvPolynomial.C (v i r) * MvPolynomial.X r := fun _ => rfl
      simp_rw [hlin]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.smul_eq_C_mul]
    rw [hprod, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    have hw : w = ∑ s : Fin N, w s • (Pi.single s (1 : ℂ) : Fin N → ℂ) := by
      ext t; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  have hfun : (fun pair : (Fin m → (Fin N → ℂ)) × (Fin N → ℂ) =>
      T (∏ i : Fin m, symLinear N (pair.1 i)) pair.2) =
      fun pair => ∑ f : Fin m → Fin N, ∑ s : Fin N,
        ((∏ i : Fin m, pair.1 i (f i)) * pair.2 s) *
          T (∏ i : Fin m, MvPolynomial.X (f i)) (Pi.single s 1) := by
    ext ⟨v, w⟩; exact hexpand v w
  rw [hfun]
  refine cont_finset_sum Finset.univ fun f _ => cont_finset_sum Finset.univ fun s _ => ?_
  refine Continuous.mul ?_ continuous_const
  refine Continuous.mul ?_ ((continuous_apply s).comp continuous_snd)
  exact cont_finset_prod Finset.univ fun i _ =>
    (continuous_apply (f i)).comp ((continuous_apply i).comp continuous_fst)

/-- The set of simultaneous solutions `IsGridSolution B` is closed in `LineFamily N`. -/
lemma isClosed_isGridSolution {N : ℕ}
    (B : (m : ℕ) → 1 ≤ m → ℤ → SymPoly N →ₗ[ℂ] ((Fin N → ℂ) →ₗ[ℂ] ℂ)) :
    IsClosed {p : LineFamily N | IsGridSolution B p} := by
  have heq : {p : LineFamily N | IsGridSolution B p} =
      ⋂ (m : PosNat) (l : ℤ) (k : Fin m.1 → ℚ),
        (fun p : LineFamily N =>
          B m.1 m.2 l (∏ i : Fin m.1, symLinear N (p.1 (k i)).1)
            (p.2 m ((l : ℚ) + ∑ i : Fin m.1, k i)).1) ⁻¹' ({0} : Set ℂ) := by
    ext p; simp [IsGridSolution]
  rw [heq]
  refine isClosed_iInter fun m => isClosed_iInter fun l => isClosed_iInter fun k => ?_
  have hcont1 : Continuous (fun p : LineFamily N => fun i : Fin m.1 => (p.1 (k i)).1) :=
    continuous_pi fun i => continuous_subtypeVal.comp ((continuous_apply (k i)).comp continuous_fst)
  have hcont2 : Continuous (fun p : LineFamily N => (p.2 m ((l : ℚ) + ∑ i : Fin m.1, k i)).1) :=
    continuous_subtypeVal.comp
      ((continuous_apply ((l : ℚ) + ∑ i : Fin m.1, k i)).comp
        ((continuous_apply m).comp continuous_snd))
  exact isClosed_singleton.preimage ((continuous_bilinear_eval (B m.1 m.2 l)).comp (hcont1.prodMk hcont2))

/-- Helper: in `Fin e → ℂ`, a family of vectors `{v j | j ∈ S}` spans `⊤` iff there exists an
`e`-tuple `f : Fin e → S` whose matrix determinant is nonzero. -/
lemma exists_det_ne_zero_of_span_eq_top {e : ℕ} {ι : Type*} (v : ι → (Fin e → ℂ))
    (hspan : Submodule.span ℂ (Set.range v) = ⊤) :
    ∃ f : Fin e → ι, Matrix.det (Matrix.of fun r c => v (f r) c) ≠ 0 := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent ℂ (Set.range v)
  have htop : Submodule.span ℂ (Set.range ((↑) : s → (Fin e → ℂ))) = ⊤ := by
    simpa using hs_span.trans hspan
  let b : Module.Basis s ℂ (Fin e → ℂ) := Module.Basis.mk hs_indep htop.ge
  have : Finite s := Module.Finite.finite_basis b
  let : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = e := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e_s : Fin e ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  choose g hg using fun x : s => hs_sub x.2
  refine ⟨fun r => g (e_s r), ?_⟩
  let b' : Module.Basis (Fin e) ℂ (Fin e → ℂ) := b.reindex e_s.symm
  have hmat : Matrix.of (fun r c => v (g (e_s r)) c) =
      Matrix.of (fun r c => b' r c) := by
    ext r c
    simp only [Matrix.of_apply, b', Module.Basis.reindex_apply, Equiv.symm_symm,
      b, Module.Basis.coe_mk]
    exact congrFun (hg (e_s r)) c
  rw [hmat]
  have hindep' : LinearIndependent ℂ (Matrix.of (fun r c => b' r c)) := b'.linearIndependent
  intro h0
  have hunit : IsUnit (Matrix.of (fun r c => b' r c)) :=
    (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (fun r c => b' r c))).mp hindep'
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero h0

/-- **Lemma 21.1, Part 1 (Section 21):**
If there exists a simultaneous solution `(X, U)` to the bilinear vanishing system, then there exist:
- a minimal span dimension `1 ≤ e ≤ N`,
- an injective linear map `ιE : (Fin e → ℂ) →ₗ[ℂ] (Fin N → ℂ)` (identifying the minimal span `E`),
- a simultaneous solution `p : LineFamily N` whose inputs all lie in `range ιE`,
- a positive integer `M` with `e! ∣ M`,
- a finite set `S₀ : Finset ℤ` of multiples of `e!`,
- a family of nonzero vectors `v : ℤ → (Fin e → ℂ)` with `ιE (v j) = (p.1 (j / M)).1` for all `j : ℤ`,
such that for EVERY `j : ℤ`, `{v (j + s) | s ∈ S₀}` spans `ℂ^e`. -/
theorem exists_minimal_factorial_grid {N : ℕ}
    (B : (m : ℕ) → 1 ≤ m → ℤ → SymPoly N →ₗ[ℂ] ((Fin N → ℂ) →ₗ[ℂ] ℂ))
    (hex : ∃ p : LineFamily N, IsGridSolution B p) :
    ∃ (e : ℕ) (_ : 1 ≤ e) (ιE : (Fin e → ℂ) →ₗ[ℂ] (Fin N → ℂ)) (_ : Function.Injective ιE)
      (p : LineFamily N) (_ : IsGridSolution B p)
      (M : ℕ) (_ : 1 ≤ M) (S₀ : Finset ℤ)
      (v : ℤ → (Fin e → ℂ)),
      (∀ j : ℤ, v j ≠ 0) ∧
      (∀ j : ℤ, ιE (v j) = (p.1 ((j : ℚ) / (M : ℚ))).1) ∧
      (∀ s ∈ S₀, ((e.factorial : ℕ) : ℤ) ∣ s) ∧
      (∀ j : ℤ, Submodule.span ℂ ((fun s => v (j + s)) '' (S₀ : Set ℤ)) = ⊤) := by
  classical
  have hdim_ex : ∃ e : ℕ, ∃ p : LineFamily N, IsGridSolution B p ∧
      Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : ℚ => (p.1 k).1)) = e := by
    obtain ⟨p₀, hp₀⟩ := hex
    exact ⟨_, p₀, hp₀, rfl⟩
  let e : ℕ := Nat.find hdim_ex
  obtain ⟨p, hp_sol, hp_dim⟩ := Nat.find_spec hdim_ex
  let E : Submodule ℂ (Fin N → ℂ) := Submodule.span ℂ (Set.range fun k : ℚ => (p.1 k).1)
  have hE_dim : Module.finrank ℂ E = e := hp_dim
  have he_pos : 1 ≤ e := by
    have hv0_ne : (p.1 0).1 ≠ 0 := by
      intro h0
      have h1 := (p.1 0).2
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hpos : 0 < Module.finrank ℂ E := Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨(p.1 0).1, Submodule.subset_span ⟨0, rfl⟩⟩, by simp [hv0_ne]⟩
    omega
  let bE : Module.Basis (Fin e) ℂ E := Module.finBasisOfFinrankEq ℂ E hE_dim
  let eE : (Fin e → ℂ) ≃ₗ[ℂ] E := bE.equivFun.symm
  let ιE : (Fin e → ℂ) →ₗ[ℂ] (Fin N → ℂ) := E.subtype.comp eE.toLinearMap
  have hιE_inj : Function.Injective ιE := E.injective_subtype.comp eE.injective
  let orb : Set (LineFamily N) := Set.range fun b : ℚ => shiftLineFamily b p
  let K : Set (LineFamily N) := closure orb
  have hK_compact : IsCompact K := isClosed_closure.isCompact
  have hK_sol : ∀ q ∈ K, IsGridSolution B q := by
    have hsub : orb ⊆ {q : LineFamily N | IsGridSolution B q} := by
      rintro _ ⟨b, rfl⟩; exact isGridSolution_shift B hp_sol b
    exact closure_minimal hsub (isClosed_isGridSolution B)
  have hE_closed : IsClosed (E : Set (Fin N → ℂ)) := E.isClosed_of_finiteDimensional
  have hK_memE : ∀ q ∈ K, ∀ k : ℚ, (q.1 k).1 ∈ E := by
    intro q hq k
    have hclosed : IsClosed {r : LineFamily N | (r.1 k).1 ∈ E} :=
      hE_closed.preimage (continuous_subtypeVal.comp ((continuous_apply k).comp continuous_fst))
    have hsub : orb ⊆ {r : LineFamily N | (r.1 k).1 ∈ E} := by
      rintro _ ⟨b, rfl⟩
      exact Submodule.subset_span ⟨k + b, rfl⟩
    exact closure_minimal hsub hclosed hq
  have hK_span : ∀ q ∈ K, Submodule.span ℂ (Set.range fun k : ℚ => (q.1 k).1) = E := by
    intro q hq
    have hle : Submodule.span ℂ (Set.range fun k : ℚ => (q.1 k).1) ≤ E := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hK_memE q hq k
    have hdim_le : Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : ℚ => (q.1 k).1)) ≤ e := by
      rw [← hE_dim]; exact Submodule.finrank_mono hle
    have hdim_ge : e ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : ℚ => (q.1 k).1)) :=
      Nat.find_min' hdim_ex ⟨q, hK_sol q hq, rfl⟩
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  obtain ⟨πE, hπE_comp⟩ := LinearMap.exists_leftInverse_of_injective ιE (LinearMap.ker_eq_bot.mpr hιE_inj)
  have hπE : ∀ y, πE (ιE y) = y := fun y => congrFun (congrArg DFunLike.coe hπE_comp) y
  let detFn (f : Fin e → ℚ) (q : LineFamily N) : ℂ :=
    Matrix.det (Matrix.of fun r c => πE (q.1 (f r)).1 c)
  have hdet_cont : ∀ f : Fin e → ℚ, Continuous (detFn f) := by
    intro f
    unfold detFn
    rw [show (fun q : LineFamily N => Matrix.det (Matrix.of fun r c => πE (q.1 (f r)).1 c)) =
        fun q => ∑ σ : Equiv.Perm (Fin e),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin e, πE (q.1 (f (σ r))).1 r by
      ext q; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
    refine cont_finset_sum Finset.univ fun σ _ => Continuous.mul continuous_const ?_
    refine cont_finset_prod Finset.univ fun r _ => ?_
    have hπ_cont : Continuous (fun v : Fin N → ℂ => πE v r) :=
      (continuous_apply r).comp (LinearMap.continuous_of_finiteDimensional πE)
    exact hπ_cont.comp (continuous_subtypeVal.comp ((continuous_apply (f (σ r))).comp continuous_fst))
  have hcov : K ⊆ ⋃ f : Fin e → ℚ, {q : LineFamily N | detFn f q ≠ 0} := by
    intro q hq
    rw [Set.mem_iUnion]
    have hspan_e : Submodule.span ℂ (Set.range fun k : ℚ => πE (q.1 k).1) = ⊤ := by
      have hmap : Submodule.map πE (Submodule.span ℂ (Set.range fun k : ℚ => (q.1 k).1)) =
          Submodule.span ℂ (Set.range fun k : ℚ => πE (q.1 k).1) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [← hmap, hK_span q hq, Submodule.eq_top_iff']
      intro y
      refine ⟨ιE y, (eE y).2, hπE y⟩
    obtain ⟨f, hf⟩ := exists_det_ne_zero_of_span_eq_top (fun k => πE (q.1 k).1) hspan_e
    exact ⟨f, hf⟩
  have hopen : ∀ f : Fin e → ℚ, IsOpen {q : LineFamily N | detFn f q ≠ 0} := fun f =>
    (isClosed_eq (hdet_cont f) continuous_const).isOpen_compl
  obtain ⟨T, hTcov⟩ := hK_compact.elim_finite_subcover _ hopen hcov
  let F : Finset ℚ := T.biUnion fun f => Finset.univ.image f
  have hF_span : ∀ b : ℚ,
      Submodule.span ℂ ((fun k => πE (p.1 (k + b)).1) '' (F : Set ℚ)) = ⊤ := by
    intro b
    have hmemK : shiftLineFamily b p ∈ K := subset_closure ⟨b, rfl⟩
    have hmemU := hTcov hmemK
    rw [Set.mem_iUnion₂] at hmemU
    obtain ⟨f, hfT, hdet_ne⟩ := hmemU
    have hindep : LinearIndependent ℂ (fun r : Fin e => πE (p.1 (f r + b)).1) := by
      have hunit : IsUnit (Matrix.of (fun r c => πE (p.1 (f r + b)).1 c)).det :=
        isUnit_iff_ne_zero.mpr hdet_ne
      exact (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (fun r c => πE (p.1 (f r + b)).1 c))).mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr hunit)
    have hspan_f : Submodule.span ℂ (Set.range fun r : Fin e => πE (p.1 (f r + b)).1) = ⊤ := by
      have hfin := finrank_span_eq_card hindep
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [Module.finrank_fin_fun]
      simpa using hfin
    refine top_unique ?_
    rw [← hspan_f]
    refine Submodule.span_mono ?_
    rintro _ ⟨r, rfl⟩
    refine ⟨f r, ?_, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨f, hfT, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩
  let D : ℕ := ∏ k ∈ F, k.den
  have hD_pos : 1 ≤ D := by
    have : 0 < D := Finset.prod_pos fun k _ => k.pos
    omega
  let M : ℕ := D * e.factorial
  have hM_pos : 1 ≤ M := Nat.mul_pos hD_pos (Nat.factorial_pos e)
  have hMk_int : ∀ k ∈ F, ∃ m : ℤ, ((M : ℚ) * k = (m : ℚ)) ∧ (((e.factorial : ℕ) : ℤ) ∣ m) := by
    intro k hk
    have hdvd : k.den ∣ D := Finset.dvd_prod_of_mem (fun x : ℚ => x.den) hk
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨((e.factorial : ℕ) : ℤ) * ((q : ℤ) * k.num), ?_, dvd_mul_right _ _⟩
    have hMk : (M : ℚ) * k = ((e.factorial : ℕ) : ℚ) * ((q : ℚ) * ((k.den : ℚ) * k)) := by
      dsimp only [M]; rw [hq]; push_cast; ring
    have hden_mul : (k.den : ℚ) * k = (k.num : ℚ) := by
      rw [mul_comm, Rat.mul_den_eq_num]
    rw [hMk, hden_mul]
    push_cast
    ring
  choose m_of hm_eq hm_dvd using fun k : {k // k ∈ F} => hMk_int k.1 k.2
  let S₀ : Finset ℤ := F.attach.image m_of
  let v : ℤ → (Fin e → ℂ) := fun j => πE (p.1 ((j : ℚ) / (M : ℚ))).1
  have hιv : ∀ j : ℤ, ιE (v j) = (p.1 ((j : ℚ) / (M : ℚ))).1 := by
    intro j
    have hmemE : (p.1 ((j : ℚ) / (M : ℚ))).1 ∈ E := Submodule.subset_span ⟨_, rfl⟩
    let y : Fin e → ℂ := eE.symm ⟨(p.1 ((j : ℚ) / (M : ℚ))).1, hmemE⟩
    have hy : ιE y = (p.1 ((j : ℚ) / (M : ℚ))).1 := by
      simp [ιE, y]
    have hv_eq : v j = y := by
      dsimp only [v]
      rw [← hy, hπE y]
    rw [hv_eq, hy]
  refine ⟨e, he_pos, ιE, hιE_inj, p, hp_sol, M, hM_pos, S₀, v, ?_, hιv, ?_, ?_⟩
  · intro j h0
    have h1 := hιv j
    rw [h0, map_zero] at h1
    have hnorm := (p.1 ((j : ℚ) / (M : ℚ))).2
    rw [← h1, norm_zero] at hnorm
    norm_num at hnorm
  · intro s hs
    simp only [S₀, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hs
    obtain ⟨k, hk, rfl⟩ := hs
    exact hm_dvd ⟨k, hk⟩
  · intro j
    have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hspan_j := hF_span ((j : ℚ) / (M : ℚ))
    convert hspan_j using 2
    ext y
    simp only [Set.mem_image, Finset.mem_coe, S₀, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨k, hk, ?_⟩
      dsimp only [v]
      have harg : k + (j : ℚ) / (M : ℚ) = ((j + m_of ⟨k, hk⟩ : ℤ) : ℚ) / (M : ℚ) := by
        push_cast
        rw [← hm_eq ⟨k, hk⟩]
        field_simp [hM_ne]
        ring
      rw [harg]
    · rintro ⟨k, hk, rfl⟩
      refine ⟨m_of ⟨k, hk⟩, ⟨k, hk, rfl⟩, ?_⟩
      dsimp only [v]
      have harg : ((j + m_of ⟨k, hk⟩ : ℤ) : ℚ) / (M : ℚ) = k + (j : ℚ) / (M : ℚ) := by
        push_cast
        rw [← hm_eq ⟨k, hk⟩]
        field_simp [hM_ne]
        ring
      rw [harg]

end BilliardRigidity
