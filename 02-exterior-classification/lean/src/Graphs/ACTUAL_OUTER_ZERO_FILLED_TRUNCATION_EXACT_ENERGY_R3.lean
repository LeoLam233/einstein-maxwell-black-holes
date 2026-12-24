import TOD4_GRAPH_ACTUAL_OUTER_ZERO_FILLED_TRUNCATION_CONTINUOUS_R2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Set Filter Function MeasureTheory Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The analytic use of the filled interior is only to make a convex
ball. Every unit of its weak derivative energy is an actual unit
of the physical truncation energy on the original annulus. -/
theorem actualOuterHeight_same_filled_truncation_ae_gradient_exact
    (B R₀ : ℝ) (R₀0 : 0<R₀) (u : SpaceModel→ℝ) :
    (fun x=>‖fderiv ℝ (actualOuterHeightZeroFilled B R₀ u) x‖^2) =ᵐ[(volume : Measure SpaceModel)]
      ({x : SpaceModel | R₀<‖x‖}.indicator
        (fun x=>‖fderiv ℝ (actualOuterSignedHeightTruncation B u) x‖^2)) := by
  have R : (volume : Measure SpaceModel) (sphere (0:SpaceModel) R₀)=0 :=
    Measure.addHaar_sphere_of_ne_zero volume 0 R₀0.ne'
  have A : ∀ᵐ x ∂(volume : Measure SpaceModel),‖x‖≠R₀ := ae_iff.mpr (by
    have Q : {x : SpaceModel | ¬‖x‖≠R₀}=sphere (0:SpaceModel) R₀ := by
      ext x
      change (¬‖x‖≠R₀) ↔ dist x (0:SpaceModel)=R₀
      rw [dist_eq_norm,sub_zero,not_not]
    rwa [Q])
  filter_upwards [A] with x X
  rcases lt_or_gt_of_ne X with N|N
  · have E : actualOuterHeightZeroFilled B R₀ u =ᶠ[𝓝 x] (fun _ : SpaceModel=>0) := by
      filter_upwards [continuous_norm.continuousAt.tendsto.eventually (Iio_mem_nhds N)] with y Y
      exact ite_eq_left Y.le
    rw [E.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv,norm_zero,
      zero_pow (by decide : 2≠0),indicator_of_notMem (show x∉{x : SpaceModel | R₀<‖x‖} from fun NN=>N.not_ge NN.le)]
  · have E : actualOuterHeightZeroFilled B R₀ u =ᶠ[𝓝 x] actualOuterSignedHeightTruncation B u := by
      filter_upwards [continuous_norm.continuousAt.tendsto.eventually (Ioi_mem_nhds N)] with y Y
      exact ite_eq_right Y.not_ge
    rw [E.fderiv_eq,indicator_of_mem (show x∈{x : SpaceModel | R₀<‖x‖} from N)]

theorem actualOuterHeight_same_zero_filled_truncation_reads_true_outer_height
    (B R₀ : ℝ) (B0 : 0≤B) (u : SpaceModel→ℝ) :
    actualOuterHeightZeroFilled B R₀ u =
      actualOuterSignedHeightTruncation B (fun x=>if ‖x‖≤R₀ then 0 else u x) := by
  funext x
  unfold actualOuterHeightZeroFilled actualOuterSignedHeightTruncation
  by_cases H : ‖x‖≤R₀
  · simp [H, B0]
  · simp only [ite_eq_right H]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuterHeight_same_filled_truncation_ae_gradient_exact
#print axioms EMClassification.Tod4.actualOuterHeight_same_zero_filled_truncation_reads_true_outer_height