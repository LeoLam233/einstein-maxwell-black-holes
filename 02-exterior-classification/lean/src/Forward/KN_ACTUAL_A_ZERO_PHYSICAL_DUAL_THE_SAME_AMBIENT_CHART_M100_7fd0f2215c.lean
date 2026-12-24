import TOD2_NORM_ACTUAL_CHART_MAXWELL_C1_CONTRACTIONS_R5
import TOD4_GLOBAL_ERNS_TWIST_PRIMITIVE_R3
open Set Filter Function
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]

theorem kn_actual_zero_of_an_original_oriented_dual_against_two_written_tangents_vanishes_for_every_fixed_native_Hodge_sign_without_extending_the_given_orientation_to_the_other_sheet
    (g F:MetricField M) (lor:LorentzSignature g) {U:Set M} (o:ActualOrientationOn U)
    (p:M) (z v w:SpaceTimeModel) (hz:z∈(extChartAt STModel p).target) (hd:(extChartAt STModel p).symm z∈U)
    (zero:chartB (coordTensor (actualOrientedDual o g F) p) z v w=0) (s:ℝ):
    chartB (writtenFixedHodge (coordTensor g p) (coordTensor F p) s) z v w=0:=by
  let K:=hodgeTwo (coordTensor g p) (coordTensor F p)
  have scale(T:Cov2) (a:ℝ) (rows:∀i j,T z i j=a*K z i j):
      chartB T z v w=a*chartB K z v w:=by
    rw [chartB_eval,chartB_eval]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [rows]
    ring
  have localSign: o.sign p z≠0:=by rcases o.sign_unit p z hz hd with h|h <;> rw [h] <;> norm_num
  have source:=scale (coordTensor (actualOrientedDual o g F) p) (o.sign p z) (actualOrientedDual_chart_receipt o g F lor p z hz hd)
  have common:chartB K z v w=0:=(mul_eq_zero.mp (source.symm.trans zero)).resolve_left localSign
  rw [scale _ s (fun _ _=>rfl),common,mul_zero]
end
end EMClassification
#print axioms EMClassification.kn_actual_zero_of_an_original_oriented_dual_against_two_written_tangents_vanishes_for_every_fixed_native_Hodge_sign_without_extending_the_given_orientation_to_the_other_sheet
