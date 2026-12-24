import TOD4_GRAPH_APPENDIX_ACTUAL_MATERIAL_C1_H2_READ
import TOD4_SCHAUDER_ACTUAL_HOLDER_SCALAR_ARITHMETIC_R2

/-! The local bounded Cα functions are entered in the real
L² class on the same physical ball. No measurability of a
chosen extension outside that ball is needed. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

theorem actualGraph_local_measured_L2_from_true_closedBall_bound
    (z : SpaceModel) (R C : ℝ) (f : SpaceModel→ℝ)
    (FC : ContinuousOn f (closedBall z R))
    (H : ∀ x∈closedBall z R,|f x|≤C) :
    MemLp f 2 ((volume : Measure SpaceModel).restrict (ball z R)) := by
  classical
  let O := ball z R
  let K := closedBall z R
  let μ := (volume : Measure SpaceModel).restrict O
  let _ : IsFiniteMeasure μ := actualGraph_ball_has_finite_native_restriction z R
  let q := K.piecewise f 0
  have qm : Measurable q := FC.measurable_piecewise continuous_const.continuousOn measurableSet_closedBall
  have a : q=ᵐ[μ]f := (ae_restrict_mem isOpen_ball.measurableSet).mono
    (fun x hx=>piecewise_eq_of_mem K f 0 (ball_subset_closedBall hx))
  refine MemLp.of_bound (qm.aestronglyMeasurable.congr a) C ?_
  exact (ae_restrict_mem isOpen_ball.measurableSet).mono (fun x hx=>by
    rw [Real.norm_eq_abs]
    exact H x (ball_subset_closedBall hx))

theorem actualGraph_local_Holder_mono_domain
    (U O : Set SpaceModel) (s : U⊆O) (α C : ℝ) (f : SpaceModel→ℝ)
    (H : ActualGraphLocalScalarHolderBound O α C f) :
    ActualGraphLocalScalarHolderBound U α C f :=
  ⟨fun x hx=>H.1 x (s hx),fun x hx y hy=>H.2 x (s hx) y (s hy)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_local_measured_L2_from_true_closedBall_bound
#print axioms EMClassification.Tod4.actualGraph_local_Holder_mono_domain