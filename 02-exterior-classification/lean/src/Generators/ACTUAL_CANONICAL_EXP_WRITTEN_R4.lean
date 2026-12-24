import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_EXP_PHASE_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_EXP_COMMON_LAUNCH_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actualExpBase_in_same_written_chart (p : M)
    {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hp : O ⊆ (extChartAt STModel p).target)
    {u : GeodesicState} (hu : u ∈ A.domain) :
    extChartAt STModel p (H.actualExpBase (phaseOut p u)) = A.exp u := by
  rw [H.actualExpBase_eq_written_launch p A hp hu]
  apply (extChartAt STModel p).right_inv
  apply hp
  rw [← A.unitArc_one hu]
  exact (A.unitArc_true hu 1 ⟨by norm_num,le_rfl⟩).1

theorem actualExpBase_written_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : M) {O : Set SpaceTimeModel} {z : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (hp : O ⊆ (extChartAt STModel p).target)
    {x : E} {u : E → GeodesicState}
    (hu : ContDiffAt ℝ (1+1) u x) (hx : u x ∈ A.domain) :
    ContDiffAt ℝ (1+1) (fun y => extChartAt STModel p
      (H.actualExpBase (phaseOut p (u y)))) x := by
  apply ((A.joint_regular hx).snd.comp x hu).congr_of_eventuallyEq
  filter_upwards [hu.continuousAt.eventually (A.domain_open.mem_nhds hx)] with y hy
  exact H.actualExpBase_in_same_written_chart p A hp hy

theorem actualExpBase_written_rest_derivative
    (p : M) {O P : Set SpaceTimeModel} {z w : SpaceTimeModel}
    (A : ActualChartIVP (coordTensor H.g p) O z)
    (B : ActualChartIVP (coordTensor H.g p) P w)
    (hp : O ⊆ (extChartAt STModel p).target)
    (hq : P ⊆ (extChartAt STModel p).target)
    (hx : (w,0) ∈ A.domain) :
    HasFDerivAt (fun u => extChartAt STModel p (H.actualExpBase (phaseOut p u)))
      (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel +
        ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel) (w,0) := by
  have h := A.exp_deriv_neighboring_rest B
    (actualWritten_regularSpray H.g H.g_smooth H.lorentz p (union_subset hp hq)) hx
  apply h.congr_of_eventuallyEq
  filter_upwards [A.domain_open.mem_nhds hx] with u hu
  exact H.actualExpBase_in_same_written_chart p A hp hu

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualExpBase_in_same_written_chart
#print axioms EMClassification.ClassificationInput.actualExpBase_written_contDiffAt
#print axioms EMClassification.ClassificationInput.actualExpBase_written_rest_derivative