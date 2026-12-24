import TOD2_FORWARD_MP_ACTUAL_SINGLE_RAW_H_RECEIPT_AND_SPATIAL_MARK_FIX_EVERY_CHARGE_M15
import TOD2_FORWARD_MP_ACTUAL_ALL_TRUE_ORBIT_ENDS_AND_CENTER_CHARGES_FROM_ANY_MATCHED_H_M16
import TOD2_FORWARD_MP_ACTUAL_TRUE_MATCHING_CHART_READS_ORIGINAL_ADM_TOTAL_MASS_M15
import TOD2_FORWARD_MP_ACTUAL_FULL_COVARIANT_ORIENTED_REMARK_OF_THE_SAME_PHYSICAL_MATCH_M17
import TOD2_REALIZATION_MP_ACTUAL_PUBLISHED_ALL_ORIGINAL_LABELS_DEGENERATE_R3
import integration_tod3.RecoveryActualGenuineMatchingMPHasMarkedOriginalADMEndNormalForm

/-! Whole forward MP branch of the actual public exterior classification
from *any* genuine full metric, field and generator match.  The actual
source ADM rest end determines the positive spatial marking, even when
the incoming match had a reflected sphere orientation. All original
orbit ends, the mass, outer signed charges, each individual physical
center charge, and degeneracy are proved rather than added as inputs. -/
namespace EMClassification.MPCenters
open Set Function Filter Topology GeodesicPath ConverseGlue Tod3.Recovery Tod3.RestHarmonic
open scoped ContDiff Manifold Topology NNReal BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_every_genuine_multi_center_identification_proves_the_original_exterior_classification
    (H:ClassificationInput (M:=M) (S:=S)) {k:ℕ} (P:MPCenters k) (hk:2≤k)
    (α θ:ℝ) (C:ChartDiffeo H.outside (MPregion P)) (m:MatchesMPInAt H P α θ C) :
    ExteriorClassificationConclusion H := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  obtain ⟨X,⟨p,p1,lip⟩,_,charges⟩:=mp_actual_original_developing_spatial_mark_alone_determines_all_physical_charges H 0
  obtain ⟨R,_,e,_,_,A,S₀,B,L,Rraw,_,l0,_,_,near,registration⟩:=
    actual_recovery_genuine_matching_MP_has_marked_original_ADM_end_normal_form H 0 X p p1 lip P α θ C m
  let Y:=actualRecoveryMatchingMPSpatialDevelopment H 0 X C ∘ e.symm
  let Q:=P.mpActualOrthogonallyRelabeledConfiguration A.symm
  let C':=P.mpActualOrthogonallyRemarkMatchingChart A.symm H.outside C
  let θ':=mpActualOrthogonalRemarkAngle A.symm θ
  have match':MatchesMPInAt H Q α θ' C':=P.mp_actual_same_physical_exterior_rematches_after_orthogonal_relabeling_of_any_handedness H A.symm α θ C m
  obtain ⟨D,outer,inner⟩:=charges Q α θ' C' match' (fun y=>A.symm (Y y)) S₀ L l0
    (fun y hy=>(near y hy).2.2.2) Rraw (fun x hx=>
      (mp_actual_four_orthogonal_relabel_reads_same_clock_and_rotated_space A.symm (C.toFun (H.selectedEnd.ι x))).2.1.trans
        (congrArg (fun z:SpaceModel=>A.symm z) (registration x hx).2))
  have positive:0<k:=by omega
  obtain ⟨T,chosen,labels,_,_⟩:=Q.mp_actual_matching_chart_alone_identifies_the_true_outer_and_all_charged_labeled_inner_ends H positive α θ' C' match'
  let mass:ℝ:=∑i:Fin k,Q.mass i
  refine ⟨T none,chosen,k,positive,labels,mass*Real.cos θ',mass*Real.sin θ',mass,α,D,outer,?_,Or.inr ?_⟩
  · exact Q.mp_actual_any_matched_original_exterior_reads_the_total_mass_of_its_real_poles H positive α θ' C' match'
  · exact ⟨hk,Q,θ',C',match',Q.mp_actual_published_every_same_original_label_has_zero_surface_gravity,inner,rfl,rfl,rfl⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_every_genuine_multi_center_identification_proves_the_original_exterior_classification
