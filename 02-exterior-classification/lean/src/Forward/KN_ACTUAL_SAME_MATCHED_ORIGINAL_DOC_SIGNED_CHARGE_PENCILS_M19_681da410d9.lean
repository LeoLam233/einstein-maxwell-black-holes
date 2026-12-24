import TOD2_FORWARD_KN_ACTUAL_ORIGINAL_CARTESIAN_REST_CHART_READS_THE_GENERATOR_METRIC_AND_DYONIC_FIELD_M19
import TOD2_FORWARD_ACTUAL_ONE_SOURCE_HODGE_FROM_INVERSE_TENSOR_READS_OF_ANY_GENUINE_EXTERIOR_CHART_M18
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_HODGE_GLOBAL_EVEN_AT_POLES_R4_M4

/-! On an arbitrary true KN match, one actual source Hodge tensor is
defined across the entire original exterior and has the rotated
electric/magnetic signed pencil in every true native tangent plane,
not just along the Boyer-Lindquist polar chart or the far end. -/
namespace EMClassification.KNParameters
open Set Function Filter Topology KNConverse ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_any_original_Kerr_Newman_match_has_one_physical_dual_with_the_same_rotated_charges
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α θ:ℝ) (C:ActualKNForwardMatchedPair H p α θ) :
    let P:=p.toPhysicalConverse
    let U:=knActualShiftedFourCartesianOpen P
    let q:=p.electric*Real.cos θ
    let s:=p.electric*Real.sin θ
    ∃(F:ChartDiffeo H.outside (U:Set E)) (B:MetricField M),ActualDualOn H.outside H.g H.F B ∧
      (∀x∈H.outside,(C.toFun x).2.1=‖spatialOf (F.toFun x)‖+P.M)∧
      ∀z:U,let x:=F.invFun z.val
        let J:=mfderiv STModel STModel F.invFun z.val
        J (eAxis 0)=α • H.T x∧∀u v:E,
          H.g x (J u) (J v)=chartB (knActualCompactWrittenMetric P) z.val u v ∧
          H.F x (J u) (J v)=chartB (knActualCartesianWrittenFaraday P q s) z.val u v ∧
          B x (J u) (J v)=chartB (knActualCartesianWrittenFaraday P (-s) q) z.val u v := by
  intro P U q s
  obtain ⟨F,rad,pair⟩:=p.kn_actual_same_original_physical_Cartesian_match_reads_the_scaled_generator_and_both_signed_tensors H α θ C
  obtain ⟨B,dual,read⟩:=actual_inverse_tensors_of_one_physical_diffeomorphism_produce_same_original_Hodge_everywhere H
    (U:Set E) U.isOpen F (knActualCompactWrittenMetric P) (knActualCartesianWrittenFaraday P q s)
    (knActualCartesianWrittenFaraday P (-s) q)
    (fun z Z=>kn_actual_same_Cartesian_written_metric_true_det_negative P ⟨z,Z⟩)
    (fun z Z=>kn_actual_same_Cartesian_Faraday_physical_dual_rotates_both_charges_everywhere P q s ⟨z,Z⟩)
    (fun z Z u v=>(pair ⟨z,Z⟩).2 u v)
  exact ⟨F,B,dual,rad,fun z=>⟨(pair z).1,fun u v=>⟨((pair z).2 u v).1,((pair z).2 u v).2,read _ z.property u v⟩⟩⟩

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_any_original_Kerr_Newman_match_has_one_physical_dual_with_the_same_rotated_charges
