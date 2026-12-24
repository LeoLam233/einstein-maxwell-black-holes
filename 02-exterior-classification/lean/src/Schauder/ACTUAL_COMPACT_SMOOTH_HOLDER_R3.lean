import TOD4_SCHAUDER_ACTUAL_LOCAL_DATA_TRANSPORT
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Compact first derivative control on the true coefficient
domain transfers to Cα under the original graph parameter.
Both the value and the difference are bounded. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_smooth_compact_C1_uniform_pair
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) (k : IsCompact K) (cv : Convex ℝ K)
    (f : X→ℝ) (fc : ∀ x∈K,ContDiffAt ℝ 1 f x) :
    ∃ C≥0,(∀ x∈K,|f x|≤C) ∧ ∀ x∈K,∀ y∈K,|f x-f y|≤C*‖x-y‖ := by
  let B := fun x : X=>|f x|+‖fderiv ℝ f x‖
  have bc : ContinuousOn B K := by
    intro x hx
    exact ((fc x hx).continuousAt.abs.add ((fc x hx).fderiv_right (m:=0) (by decide)).continuousAt.norm).continuousWithinAt
  obtain ⟨M,hM⟩ := k.bddAbove_image bc
  let C := max 0 M
  have hC : 0≤C := le_max_left _ _
  have b (x : X) (hx : x∈K) : B x≤C := (hM (mem_image_of_mem B hx)).trans (le_max_right _ _)
  have D (x : X) (hx : x∈K) : ‖fderiv ℝ f x‖≤C := (le_add_of_nonneg_left (abs_nonneg _)).trans (b x hx)
  refine ⟨C,hC,fun x hx=>(le_add_of_nonneg_right (norm_nonneg _)).trans (b x hx),?_⟩
  intro x hx y hy
  rw [←Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun q hq=>(fc q hq).differentiableAt (by decide)) D cv hy hx

theorem actualGraph_norm_le_fractional_power_on_small_scale
    (d α : ℝ) (d₀ : 0≤d) (d₁ : d≤1) (hα : 0<α) (hα₁ : α≤1) : d≤d^α := by
  by_cases e : d=0
  · rw [e,Real.zero_rpow hα.ne']
  · simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne d₀ (Ne.symm e)) d₁ hα₁

theorem actualGraph_Holder_coefficient_from_smooth_actual_range
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Set SpaceModel) (K : Set X) (k : IsCompact K) (cv : Convex ℝ K)
    (J : SpaceModel→X) (f : X→ℝ) (fc : ∀ x∈K,ContDiffAt ℝ 1 f x)
    (α L : ℝ) (hα : 0<α) (hα₁ : α≤1) (L₀ : 0≤L)
    (maps : MapsTo J U K) (diam : ∀ x∈U,∀ y∈U,‖x-y‖≤1)
    (JH : ∀ x∈U,∀ y∈U,‖J x-J y‖≤L*‖x-y‖) :
    ∃ C≥0,ActualGraphLocalScalarHolderBound U α C (f∘J) := by
  obtain ⟨B,hB,S,T⟩ := actualGraph_smooth_compact_C1_uniform_pair K k cv f fc
  let C := B*(1+L)
  have hC : 0≤C := mul_nonneg hB (add_nonneg zero_le_one L₀)
  refine ⟨C,hC,fun x hx=>(S _ (maps hx)).trans ?_,?_⟩
  · dsimp [C]
    nlinarith only [mul_nonneg hB L₀]
  · intro x hx y hy
    have h := (T _ (maps hx) _ (maps hy)).trans (mul_le_mul_of_nonneg_left (JH x hx y hy) hB)
    have e := actualGraph_norm_le_fractional_power_on_small_scale ‖x-y‖ α (norm_nonneg _) (diam x hx y hy) hα hα₁
    have c : B*L≤C := by dsimp [C]; nlinarith only [hB]
    exact h.trans (by
      rw [←mul_assoc]
      exact (mul_le_mul_of_nonneg_left e (mul_nonneg hB L₀)).trans
        (mul_le_mul_of_nonneg_right c (Real.rpow_nonneg (norm_nonneg _) _)))

theorem actualGraph_compact_ball_diameter_at_most_one
    (z : SpaceModel) (R : ℝ) (R₁ : R≤1/2) :
    ∀ x∈closedBall z R,∀ y∈closedBall z R,‖x-y‖≤1 := by
  intro x hx y hy
  have a : dist x z≤R := hx
  have b : dist y z≤R := hy
  rw [←dist_eq_norm]
  have s := dist_triangle_right x y z
  linarith only [s,a,b,R₁]

theorem actualGraph_actual_lipschitz_on_closed_ball_Holder
    (z : SpaceModel) (R : ℝ) (R₁ : R≤1/2) (u : SpaceModel→ℝ)
    (α : ℝ) (hα : 0<α) (hα₁ : α≤1) (L : NNReal) (lip : LipschitzWith L u) :
    ∃ C≥0,ActualGraphLocalScalarHolderBound (closedBall z R) α C u := by
  let C := |u z|+(1+|R|)*(L:ℝ)
  have C₀ : 0≤C := add_nonneg (abs_nonneg _) (mul_nonneg (add_nonneg zero_le_one (abs_nonneg _)) L.coe_nonneg)
  have CL : (L:ℝ)≤C := by dsimp only [C]; nlinarith only [abs_nonneg (u z),mul_nonneg (abs_nonneg R) L.coe_nonneg]
  refine ⟨C,C₀,?_,?_⟩
  · intro x hx
    have X := lip.dist_le_mul x z
    rw [Real.dist_eq] at X
    have d : dist x z≤R := hx
    have P : |u x|≤|u x-u z|+|u z| := calc
      _ = |(u x-u z)+u z| := congrArg abs (by ring)
      _ ≤ _ := abs_add_le _ _
    have Y := (X.trans (mul_le_mul_of_nonneg_left (d.trans (le_abs_self R)) L.coe_nonneg))
    exact P.trans (by dsimp only [C]; nlinarith only [Y,L.coe_nonneg])
  · intro x hx y hy
    have X := lip.dist_le_mul x y
    rw [Real.dist_eq,dist_eq_norm] at X
    have d := actualGraph_norm_le_fractional_power_on_small_scale ‖x-y‖ α (norm_nonneg _)
      (actualGraph_compact_ball_diameter_at_most_one z R R₁ x hx y hy) hα hα₁
    exact (X.trans (mul_le_mul_of_nonneg_left d L.coe_nonneg)).trans
      (mul_le_mul_of_nonneg_right CL (Real.rpow_nonneg (norm_nonneg _) _))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_smooth_compact_C1_uniform_pair
#print axioms EMClassification.Tod4.actualGraph_norm_le_fractional_power_on_small_scale
#print axioms EMClassification.Tod4.actualGraph_Holder_coefficient_from_smooth_actual_range
#print axioms EMClassification.Tod4.actualGraph_compact_ball_diameter_at_most_one
#print axioms EMClassification.Tod4.actualGraph_actual_lipschitz_on_closed_ball_Holder
