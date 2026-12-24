import TOD4_DEGENERATE_END_ACTUAL_NH_GALERKIN_PHYSICAL_BILINEAR_KERNEL_R2
import TOD4_DEGENERATE_END_ACTUAL_NH_DENSITY_CLOSED_UNIT_CANDIDATES_R2
import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_PHYSICAL_SCREEN_COMPACTNESS_R2
import Mathlib.Analysis.SpecificLimits.Basic

namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ENNReal BigOperators
noncomputable section
set_option autoImplicit false

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every finite list of genuine smooth tests is paid by the same physical
trial space. Its finite-dimensional subspace is the span of the indicated
test vectors and the actual constant, not a separately supplied Galerkin
approximation. -/
theorem c30rTod5_the_physical_Galerkin_zero_row_pays_any_finite_list_in_the_same_angular_trial_space
    {J : Type*} (w : J→E) (s : Finset J)
    (G K : E→ₗ[ℝ]H) (one : E) (oneNZ : one≠0) (G1 : G one=0)
    (C : ℝ) (C₀ : 0≤C) (Kb : ∀u,‖K u‖≤C*‖u‖) :
    ∃ u:E,‖u‖=1 ∧ ‖G u‖≤C ∧ ∀ j∈s,inner ℝ (G u+K u) (G (w j))=0 := by
  classical
  let X : Set E := insert one (w '' (↑s:Set J))
  let V : Submodule ℝ E := Submodule.span ℝ X
  have hX : X.Finite := (s.finite_toSet.image w).insert one
  let _ : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hX
  let v₁ : V := ⟨one,Submodule.subset_span (mem_insert _ _)⟩
  have V₁ : v₁≠0 := by
    intro Z
    exact oneNZ (congrArg (fun v:V=>(v:E)) Z)
  let D := G.comp V.subtype
  let B := K.comp V.subtype
  have DG : D v₁=0 := G1
  have bnd (z : V) : ‖B z‖≤C*‖z‖ := Kb z
  obtain ⟨z,Z,HZ,test⟩ := actualNH_finite_Galerkin_bilinear_same_weak_kernel D B v₁ V₁ DG C C₀ bnd
  refine ⟨z,Z,HZ,fun j J=>?_⟩
  let sj : V := ⟨w j,Submodule.subset_span (mem_insert_of_mem _ (mem_image_of_mem w J))⟩
  exact test sj

/-- Actual scalar Galerkin data, the same area L² measure and the same
finite squared-gradient estimates in the actual compact angle rooms give
one nonzero weak scalar in all tests. This consumes the local density
return maps and true derivatives once. It assumes neither a global weak
solution nor a dense pre-enumerated sequence of smooth test fields. -/
theorem c30rTod5_the_same_physical_angular_trial_space_and_its_local_energy_returns_give_one_unit_weak_density
    {L T I : Type*} [MeasurableSpace L] [Fintype I]
    (μ : Measure L) (A : E→ₗᵢ[ℝ]Lp ℝ 2 μ)
    (G K : E→ₗ[ℝ]H) (one : E) (oneNZ : one≠0) (G1 : G one=0)
    (C : ℝ) (C₀ : 0≤C) (Kb : ∀u,‖K u‖≤C*‖u‖)
    (w : T→E) (test : T→Lp ℝ 2 μ→L[ℝ]ℝ)
    (tr : ∀ (u : E) (t : T),test t (A u)=inner ℝ (G u+K u) (G (w t)))
    (a b M P : I→ℝ) (P₀ : ∀ i,0≤P i)
    (loc : E→∀ i,Lp ℝ 2 (actualNHScreenSquareMeasure (a i) (b i)))
    (back : ∀ i,Lp ℝ 2 (actualNHScreenSquareMeasure (a i) (b i))→L[ℝ]Lp ℝ 2 μ)
    (patch : ∀ u,∑ i,back i (loc u i)=A u)
    (f fx fy : I→E→ℝ→ℝ→ℝ)
    (cf : ∀ i u,Continuous (fun y : ℝ×ℝ=>f i u y.1 y.2))
    (cx : ∀ i u,Continuous (fun y : ℝ×ℝ=>fx i u y.1 y.2))
    (cy : ∀ i u,Continuous (fun y : ℝ×ℝ=>fy i u y.1 y.2))
    (dx : ∀ i u x y,HasDerivAt (fun t=>f i u t y) (fx i u x y) x)
    (dy : ∀ i u x y,HasDerivAt (fun t=>f i u x t) (fy i u x y) y)
    (repr : ∀ i u,(fun y=>loc u i y)=ᵐ[actualNHScreenSquareMeasure (a i) (b i)]
          (fun y=>f i u y.1 y.2))
    (hb : ∀ i u,‖u‖=1→‖G u‖≤C→‖loc u i‖≤M i)
    (grad : ∀ i u,‖u‖=1→‖G u‖≤C→
       (∫ x,(fx i u x.1 x.2)^2 ∂actualNHScreenSquareMeasure (a i) (b i))+
       (∫ x,(fy i u x.1 x.2)^2 ∂actualNHScreenSquareMeasure (a i) (b i))≤P i) :
    ∃ v : Lp ℝ 2 μ,‖v‖=1 ∧ ∀ t,test t v=0 := by
  classical
  let S : Set E := {x | ‖x‖=1 ∧ ‖G x‖≤C}
  let U : Set (Lp ℝ 2 μ) := A '' S
  have un : ∀ x∈U,‖x‖=1 := by
    rintro _ ⟨u,hu,rfl⟩
    rw [A.norm_map]
    exact hu.1
  have fin (s : Finset T) : ∃ u∈U,∀ t∈s,test t u=0 := by
    obtain ⟨u,U,G',W⟩ :=
      c30rTod5_the_physical_Galerkin_zero_row_pays_any_finite_list_in_the_same_angular_trial_space
        w s G K one oneNZ G1 C C₀ Kb
    exact ⟨A u,⟨u,⟨U,G'⟩,rfl⟩,fun t ht=>(tr u t).trans (W t ht)⟩
  have trial (u : ℕ→Lp ℝ 2 μ) (hu : ∀ n,u n∈U) :
       ∃ z : Lp ℝ 2 μ,∃ j : ℕ→ℕ,StrictMono j ∧ Tendsto (u∘j) atTop (𝓝 z) := by
    choose y hS Y using hu
    have H (n : ℕ) : ∑ i,back i (loc (y n) i)=u n := (patch _).trans (Y n)
    exact actualNH_same_physical_screen_finite_partition_strong_L2 μ a b M P P₀ u
      (fun i n=>f i (y n)) (fun i n=>fx i (y n)) (fun i n=>fy i (y n))
      (loc∘y) back H (fun i n=>cf i (y n)) (fun i n=>cx i (y n))
      (fun i n=>cy i (y n)) (fun i n=>dx i (y n)) (fun i n=>dy i (y n))
      (fun i n=>repr i (y n)) (fun i n=>hb i (y n) (hS n).1 (hS n).2)
      (fun i n=>grad i (y n) (hS n).1 (hS n).2)
  exact actualNH_same_Sobolev_trial_finite_tests_yield_nonzero_scalar U
    (fun n : ℕ=>(1/2:ℝ)^n) (fun n=>pow_pos (by norm_num) n)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) trial un test fin

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_physical_Galerkin_zero_row_pays_any_finite_list_in_the_same_angular_trial_space
#print axioms EMClassification.Tod4.c30rTod5_the_same_physical_angular_trial_space_and_its_local_energy_returns_give_one_unit_weak_density