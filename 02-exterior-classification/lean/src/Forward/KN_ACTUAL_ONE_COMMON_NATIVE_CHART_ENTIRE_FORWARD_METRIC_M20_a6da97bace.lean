import TOD2_FORWARD_KN_ACTUAL_SAME_MATCHED_ORIGINAL_DOC_GIVES_ONE_PHYSICAL_HODGE_AND_BOTH_SIGNED_CHARGE_PENCILS_M19
import TOD2_FORWARD_ACTUAL_ANY_NORMALIZED_TRUE_CARTESIAN_STATIONARY_CHART_INTEGRATES_THE_FULL_FLOW_M17
import TOD2_FORWARD_ACTUAL_OPEN_CHART_BOTH_DERIVATIVES_ARE_MUTUAL_INVERSES_M1

/-! Both directions of the differential of the very same global
Cartesian rest chart. Together with normalized stationary translation
these identify the optical orbital metric in the original ADM chart. -/
namespace EMClassification.KNParameters
open Set Function Filter Topology KNConverse ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_preserve_the_original_Hodge_matching_chart_when_recovering_its_stationary_flow_and_forward_metric
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α:ℝ) (α0:α≠0) :
    let P:=p.toPhysicalConverse
    let U:=knActualShiftedFourCartesianOpen P
    ∀F:ChartDiffeo H.outside (U:Set E),
    (∀z:U,let J:=mfderiv STModel STModel F.invFun z.val
      J (eAxis 0)=α • H.T (F.invFun z.val) ∧
      ∀u v:E,H.g (F.invFun z.val) (J u) (J v)=chartB (knActualCompactWrittenMetric P) z.val u v)→
    (∀x∈H.outside,∀t:ℝ,F.toFun (H.flow.eval t x)=F.toFun x+(t/α) • eAxis 0)∧
      ∀x∈H.outside,∀u v:E,let K:=mfderiv STModel STModel F.toFun x
        H.g x u v=chartB (knActualCompactWrittenMetric P) (F.toFun x) (K u) (K v) := by
  intro P U F read
  have a (x:M) (X:x∈H.outside):mfderiv STModel STModel F.toFun x (α • H.T x)=eAxis 0:=by
    let z:U:=⟨F.toFun x,F.mapsTo X⟩
    let J:=mfderiv STModel STModel F.invFun z.val
    let K:=mfderiv STModel STModel F.toFun x
    have s:J (eAxis 0)=α • H.T x:=(read z).1.trans (congrArg (fun t:M=>(α • H.T t:E)) (F.left_inv X))
    have inv:=actual_marked_open_chartDiffeo_both_same_derivative_inverses H.outside U H.actualOutside_isOpen U.isOpen F x X
    exact (congrArg K s).symm.trans (inv.2.1 _)
  refine ⟨actual_any_genuine_four_chart_with_normalized_time_column_conjugates_the_whole_original_stationary_flow H U α α0 F a,?_⟩
  intro x X u v K
  let z:U:=⟨F.toFun x,F.mapsTo X⟩
  have r:=(read z).2 (K u) (K v)
  have inv:=actual_marked_open_chartDiffeo_both_same_derivative_inverses H.outside U H.actualOutside_isOpen U.isOpen F x X
  change H.g (F.invFun (F.toFun x)) (mfderiv STModel STModel F.invFun (F.toFun x) (K u))
    (mfderiv STModel STModel F.invFun (F.toFun x) (K v))=_ at r
  have iu:(mfderiv STModel STModel F.invFun (F.toFun x) (K u):E)=u:=inv.1 u
  have iv:(mfderiv STModel STModel F.invFun (F.toFun x) (K v):E)=v:=inv.1 v
  rw [iu,iv] at r
  exact (congrArg (fun t:M=>H.g t u v) (F.left_inv X)).symm.trans r

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_preserve_the_original_Hodge_matching_chart_when_recovering_its_stationary_flow_and_forward_metric
