import TOD2_FORWARD_MP_ACTUAL_ANY_GENUINE_MULTIPOLE_MATCH_CLOSES_THE_ENTIRE_FORWARD_CLASSIFICATION_BRANCH_M18
import TOD2_FORWARD_RN_ACTUAL_NORMALIZED_SINGLE_POLE_MATCH_IS_A_GENUINE_SAME_ANGLE_EXTREME_KN_MATCH_M25
import TOD2_KN_MODEL_CALIBRATION_PUBLISHED_MOMENT_M6
import TOD2_REALIZATION_KN_ACTUAL_PUBLISHED_GEOMETRIC_END_DEGENERACY_R3

/-! Any positive finite static development gives the exact published forward conclusion. One pole is put in the extreme KN branch with its physical field unchanged. -/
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

theorem mp_actual_single_pole_in_the_correct_extreme_KN_branch_of_the_original_exterior_classification
    (H:ClassificationInput (M:=M) (S:=S)) (P:MPCenters 1) (α θ:ℝ)
    (C:ChartDiffeo H.outside (MPregion P)) (m:MatchesMPInAt H P α θ C) :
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
  obtain ⟨D,outer,_inner⟩:=charges Q α θ' C' match' (fun y=>A.symm (Y y)) S₀ L l0
    (fun y hy=>(near y hy).2.2.2) Rraw (fun x hx=>
      (mp_actual_four_orthogonal_relabel_reads_same_clock_and_rotated_space A.symm (C.toFun (H.selectedEnd.ι x))).2.1.trans
        (congrArg (fun z:SpaceModel=>A.symm z) (registration x hx).2))
  have pos:0<1:=Nat.zero_lt_succ 0
  obtain ⟨T,chosen,labels,_,_⟩:=Q.mp_actual_matching_chart_alone_identifies_the_true_outer_and_all_charged_labeled_inner_ends H pos α θ' C' match'
  let K:=Q.mpActualExtremeRN
  have mass:=Q.mp_actual_any_matched_original_exterior_reads_the_total_mass_of_its_real_poles H pos α θ' C' match'
  refine ⟨T none,chosen,1,pos,labels,Q.mass 0*Real.cos θ',Q.mass 0*Real.sin θ',Q.mass 0,α,D,?_,?_,Or.inl ?_⟩
  · simpa using outer
  · simpa using mass
  · exact ⟨rfl,K,θ',Q.mp_actual_one_pole_real_exterior_match_recognizes_extreme_Reissner_Nordstrom_in_public_KN_parameters H α θ' C' match',
      K.actual_axial_cut_signed_integral_recovers_published_Ma,KNConverse.kn_actual_same_root_pays_published_end_degeneracy K,rfl,rfl,rfl⟩

theorem mp_actual_every_genuine_nonempty_static_finite_pole_match_closes_the_original_classification
    (H:ClassificationInput (M:=M) (S:=S)) {k:ℕ} (P:MPCenters k) (pos:0<k) (α θ:ℝ)
    (C:ChartDiffeo H.outside (MPregion P)) (m:MatchesMPInAt H P α θ C) :
    ExteriorClassificationConclusion H := by
  by_cases one:k=1
  · subst k
    exact P.mp_actual_single_pole_in_the_correct_extreme_KN_branch_of_the_original_exterior_classification H α θ C m
  · exact P.mp_actual_every_genuine_multi_center_identification_proves_the_original_exterior_classification H (by omega) α θ C m

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_single_pole_in_the_correct_extreme_KN_branch_of_the_original_exterior_classification
#print axioms EMClassification.MPCenters.mp_actual_every_genuine_nonempty_static_finite_pole_match_closes_the_original_classification
