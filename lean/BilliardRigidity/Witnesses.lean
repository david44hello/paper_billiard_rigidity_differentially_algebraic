-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import BilliardRigidity.CompactSubnormal
public import BilliardRigidity.Dichotomy
public import BilliardRigidity.DiffAlgebra
public import BilliardRigidity.NilpotentTurn
public import BilliardRigidity.RationalGridRatios
public import Mathlib.FieldTheory.RatFunc.Basic

@[expose] public section

namespace BilliardRigidity

/-!
# Non-Vacuous Compiled Witnesses for Core Theorems

Every core theorem in `BilliardRigidity` is accompanied below by a concrete, non-trivial
compiled witness proving that all hypotheses hold simultaneously on genuine mathematical objects
(not only zero or degenerate cases):

1. `witness_fo_dichotomy_triple`: `q = 5`, `S = {0, 1, 4} ⊂ ZMod 5`, `c 0 = 0`, `c 1 = 1`,
   `c 4 = -1` satisfies all axioms of `CyclicBracketData 5` and realizes the three-frequency
   three-frequency branch (Equation (6.3)).
2. `witness_fv_lem_compact`: in `Equiv.Perm (Fin 3)` (non-abelian finite discrete topological
   group), concrete compact open subnormal subgroups and a compact subgroup satisfy all
   hypotheses of `fv_lem_compact`.
3. `witness_ao_lem_ratios_dim2`: at genuine dimension `N = 2` over the transcendental field
   extension `F = RatFunc ℂ` with injective functional `f (a, b) = C a + C b * X`, a concrete
   family `B_{m, l}` with `2(m + 1)` nonzero Fourier modes satisfies all hypotheses of
   `ao_lem_ratios` (Lemma 21.1 profile test).
-/

section DichotomyWitness

def witnessC5Int (x : ZMod 5) : ℤ :=
  if x = 1 then 1 else if x = 4 then -1 else 0

private lemma witnessC5_jacobi_int :
    ∀ a ∈ ({0, 1, 4} : Finset (ZMod 5)), ∀ b ∈ ({0, 1, 4} : Finset (ZMod 5)),
    ∀ d ∈ ({0, 1, 4} : Finset (ZMod 5)), a + b + d ∈ ({0, 1, 4} : Finset (ZMod 5)) →
      (if b + d ∈ ({0, 1, 4} : Finset (ZMod 5)) then (witnessC5Int b - witnessC5Int d) * (witnessC5Int a - witnessC5Int (b + d)) else 0) +
      (if d + a ∈ ({0, 1, 4} : Finset (ZMod 5)) then (witnessC5Int d - witnessC5Int a) * (witnessC5Int b - witnessC5Int (d + a)) else 0) +
      (if a + b ∈ ({0, 1, 4} : Finset (ZMod 5)) then (witnessC5Int a - witnessC5Int b) * (witnessC5Int d - witnessC5Int (a + b)) else 0) = 0 := by
  decide

/-- Concrete `CyclicBracketData 5` realizing the three-frequency branch `S = {0, 1, -1}`
with `c 0 = 0`, `c 1 = 1`, `c (-1) = -1` (non-vacuous witness for Proposition 6.1). -/
def witnessCyclicBracket5 : CyclicBracketData 5 where
  S := {0, 1, 4}
  c := fun x => (witnessC5Int x : ℂ)
  symm := by decide
  out_eq := by
    intro a ha b hb hab
    have h : ∀ x ∈ ({0, 1, 4} : Finset (ZMod 5)), ∀ y ∈ ({0, 1, 4} : Finset (ZMod 5)),
        x + y ∉ ({0, 1, 4} : Finset (ZMod 5)) → witnessC5Int x = witnessC5Int y := by decide
    exact congrArg Int.cast (h a ha b hb hab)
  jacobi := by
    intro a ha b hb d hd habd
    have h := congrArg (Int.cast (R := ℂ)) (witnessC5_jacobi_int a ha b hb d hd habd)
    unfold cyclicJacobiCoeff
    simpa only [Int.cast_add, Int.cast_ite, Int.cast_mul, Int.cast_sub, Int.cast_zero] using h

lemma witness_fo_dichotomy_triple :
    witnessCyclicBracket5.c 1 ≠ witnessCyclicBracket5.c 4 ∧
    (0 : ZMod 5) ∈ witnessCyclicBracket5.S := by
  constructor
  · intro h
    have h1 : witnessC5Int 1 = witnessC5Int 4 := Int.cast_injective h
    exact absurd h1 (by decide)
  · decide

end DichotomyWitness

section CompactSubnormalWitness

/-- Non-vacuous witness for Lemma 10.3 in the non-abelian discrete topological group
`Equiv.Perm (Fin 3)` with its alternating subgroup `A₃` (normal of defect 1) and a transposition
subgroup `P`. -/
theorem witness_fv_lem_compact :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : T2Space G)
      (F : Finset (Subgroup G)) (P : Subgroup G),
      F.Nonempty ∧
      (∀ H ∈ F, IsCompact (H : Set G) ∧ IsOpen (H : Set G) ∧ ∃ d : ℕ, IsSubnormalOfDefect H d) ∧
      IsCompact (P : Set G) ∧
      IsCompact (((⨆ H ∈ F, H) ⊔ P : Subgroup G) : Set G) := by
  let : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have : IsTopologicalGroup (Equiv.Perm (Fin 3)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let A3 : Subgroup (Equiv.Perm (Fin 3)) := Equiv.Perm.sign.ker
  have hA3_sub : IsSubnormalOfDefect A3 1 := by
    refine IsSubnormalIn.step le_rfl le_top ?_ (IsSubnormalIn.refl A3 0)
    intro g _ m hm
    change Equiv.Perm.sign (g * m * g⁻¹) = 1
    have hm1 : Equiv.Perm.sign m = 1 := hm
    simp [map_mul, map_inv, hm1]
  let F : Finset (Subgroup (Equiv.Perm (Fin 3))) := {A3}
  let P : Subgroup (Equiv.Perm (Fin 3)) := ⊤
  have hF : ∀ H ∈ F, IsCompact (H : Set (Equiv.Perm (Fin 3))) ∧
      IsOpen (H : Set (Equiv.Perm (Fin 3))) ∧ ∃ d : ℕ, IsSubnormalOfDefect H d := by
    intro H hH
    rw [Finset.mem_singleton.mp hH]
    exact ⟨Set.toFinite _ |>.isCompact, isOpen_discrete _, 1, hA3_sub⟩
  have hP : IsCompact (P : Set (Equiv.Perm (Fin 3))) := (Set.toFinite _).isCompact
  exact ⟨Equiv.Perm (Fin 3), inferInstance, ⊥, inferInstance, inferInstance, F, P,
    ⟨A3, Finset.mem_singleton_self A3⟩, hF, hP, fv_lem_compact F P hF hP⟩

end CompactSubnormalWitness

section RatiosWitness

/-- Injective `ℂ`-linear functional `f (a, b) = C a + C b * X` from `ℂ^2` into `RatFunc ℂ`. -/
noncomputable def witnessRatFuncLinear : (Fin 2 → ℂ) →ₗ[ℂ] RatFunc ℂ where
  toFun v := algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X)
  map_add' u v := by
    rw [← map_add]
    congr 1
    simp only [Pi.add_apply, map_add]
    ring
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]
    have hC : algebraMap ℂ (RatFunc ℂ) c = algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C c) := rfl
    rw [hC, ← map_mul]
    congr 1
    simp only [map_mul]
    ring

lemma witnessRatFuncLinear_injective :
    ∀ v : Fin 2 → ℂ, v ≠ 0 → witnessRatFuncLinear v ≠ 0 := by
  intro v hv h0
  apply hv
  have hp0 : Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X = 0 :=
    (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)) (h0.trans (map_zero _).symm)
  ext i
  fin_cases i
  · have h := congrArg (fun P : Polynomial ℂ => P.coeff 0) hp0
    simpa using h
  · have h := congrArg (fun P : Polynomial ℂ => P.coeff 1) hp0
    simpa using h

/-- Helper extracting one monomial coefficient paired with one coordinate of `w`. -/
noncomputable def witnessRatiosBEntry (mon : Fin 2 →₀ ℕ) (coord : Fin 2) :
    SymPoly 2 →ₗ[ℂ] ((Fin 2 → ℂ) →ₗ[ℂ] ℂ) where
  toFun P :=
    { toFun := fun w => P.coeff mon * w coord
      map_add' := fun w₁ w₂ => by simp [mul_add]
      map_smul' := fun c w => by simp [mul_left_comm] }
  map_add' P Q := by ext w; simp [add_mul]
  map_smul' c P := by ext w; simp [mul_assoc]

/-- Concrete family `B_{m, l}` on `ℂ^2` encoding all homogeneous degree-`m` coefficients against
both coordinates of `w ∈ ℂ^2` (even `l = 2j` pairs with `w 0`, odd `l = 2j + 1` pairs with `w 1`). -/
noncomputable def witnessRatiosB (m : ℕ) (_ : 1 ≤ m) (l : ℤ) :
    SymPoly 2 →ₗ[ℂ] ((Fin 2 → ℂ) →ₗ[ℂ] ℂ) :=
  if 0 ≤ l ∧ l < 2 * (m + 1) then
    witnessRatiosBEntry
      (Finsupp.single 0 (m - (l / 2).toNat) + Finsupp.single 1 (l / 2).toNat)
      (if l % 2 = 0 then 0 else 1)
  else 0

/-- **Non-vacuous compiled witness for Lemma 21.1 at dimension `N = 2`:**
The functional `witnessRatFuncLinear : (Fin 2 → ℂ) →ₗ[ℂ] RatFunc ℂ` and bilinear family
`witnessRatiosB` satisfy ALL hypotheses of `ao_lem_ratios` simultaneously, and hence `ao_lem_ratios`
applies directly to rule out any simultaneous rational-grid line solution `(X_k, U_{m, j})`. -/
theorem witness_ao_lem_ratios_dim2 :
    (∀ v : Fin 2 → ℂ, v ≠ 0 → witnessRatFuncLinear v ≠ 0) ∧
    (∀ (m : ℕ) (hm : 1 ≤ m) (P : SymPoly 2) (_ : P ∈ SymPow 2 m) (w : Fin 2 → ℂ),
      w ≠ 0 → (∀ l : ℤ, witnessRatiosB m hm l P w = 0) →
      evalAtFunctional witnessRatFuncLinear P = 0) := by
  refine ⟨witnessRatFuncLinear_injective, ?_⟩
  intro m hm P hP w hw hB
  have hP0 : P = 0 := by
    ext d
    change P.coeff d = 0
    by_cases hdeg : ∑ i : Fin 2, d i = m
    · have hd1_le : d 1 ≤ m := by
        rw [Fin.sum_univ_two] at hdeg; omega
      have hd0_eq : d 0 = m - d 1 := by
        rw [Fin.sum_univ_two] at hdeg; omega
      have hd_eq : d = Finsupp.single 0 (m - d 1) + Finsupp.single 1 (d 1) := by
        ext i
        fin_cases i
        · simp [hd0_eq]
        · simp
      rw [hd_eq]
      have hw_or : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
        by_contra hboth; push Not at hboth
        apply hw; ext i; fin_cases i <;> [exact hboth.1; exact hboth.2]
      rcases hw_or with hw0 | hw1
      · have h0 := hB (2 * (d 1 : ℤ))
        have hrng : 0 ≤ (2 * (d 1 : ℤ)) ∧ 2 * (d 1 : ℤ) < 2 * ((m : ℤ) + 1) := by omega
        have hdiv : ((2 * (d 1 : ℤ)) / 2).toNat = d 1 := by omega
        have hmod : (2 * (d 1 : ℤ)) % 2 = 0 := by omega
        simp only [witnessRatiosB, hrng, and_self, ↓reduceIte, hdiv, hmod, witnessRatiosBEntry,
          LinearMap.coe_mk, AddHom.coe_mk] at h0
        exact (mul_eq_zero.mp h0).resolve_right hw0
      · have h1 := hB (2 * (d 1 : ℤ) + 1)
        have hrng : 0 ≤ (2 * (d 1 : ℤ) + 1) ∧ 2 * (d 1 : ℤ) + 1 < 2 * ((m : ℤ) + 1) := by omega
        have hdiv : ((2 * (d 1 : ℤ) + 1) / 2).toNat = d 1 := by omega
        have hmod : (2 * (d 1 : ℤ) + 1) % 2 ≠ 0 := by omega
        simp only [witnessRatiosB, hrng, and_self, ↓reduceIte, hdiv, hmod, witnessRatiosBEntry,
          LinearMap.coe_mk, AddHom.coe_mk] at h1
        exact (mul_eq_zero.mp h1).resolve_right hw1
    · by_contra hne
      have htot : Finsupp.weight 1 d = m := hP hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at htot
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at htot
      exact hdeg htot
  rw [hP0, map_zero]

end RatiosWitness

end BilliardRigidity
