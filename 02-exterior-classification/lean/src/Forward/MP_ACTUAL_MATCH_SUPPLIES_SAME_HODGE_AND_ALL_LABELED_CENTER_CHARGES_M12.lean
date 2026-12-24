import TOD2_FORWARD_MP_ACTUAL_ONE_ROTATED_HODGE_FOR_EVERY_MATCHED_ORIGINAL_DOC_M11
import TOD2_FORWARD_MP_ACTUAL_ROTATED_FLUX_ON_EACH_NATIVE_MARKED_SPHERE_M12

/-! From the forward identification itself, for every admissible
angle, recover every original labeled center's true signed fluxes.
One ambient Hodge orientation serves all centers simultaneously. -/
namespace EMClassification.MPCenters
open Set Function Filter MeasureTheory Metric Topology TopologicalSpace ConverseGlue Tod3.Recovery Tod4
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
local notation "E" => SpaceTimeModel
variable {k:ℕ}
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_forward_match_identifies_the_one_oriented_dual_and_every_labeled_center_charge
    (H:ClassificationInput (M:=M) (S:=S)) (P:MPCenters k) (a θ:ℝ)
    (C:ChartDiffeo H.outside (MPregion P)) (matchMP:MatchesMPInAt H P a θ C) :
    ∃B:MetricField M, ActualDualOn H.outside H.g H.F B ∧ MPPhysicalCenterCharges H P θ C B := by
  classical
  obtain ⟨B,D,read⟩:=mp_actual_forward_one_original_Hodge_and_both_inverse_pulls H P a θ C matchMP
  obtain ⟨δ,d0,W⟩:=P.mp_actual_small_labelled_native_spheres_are_same_and_disjoint_from_other_poles
  refine ⟨B,D,?_⟩
  intro i
  refine ⟨δ,d0,?_⟩
  intro r r0 rδ
  obtain ⟨inX,sep,S₀⟩:=W i r r0 rδ
  let c:=P.mpActualEuclideanCenter i
  let L:=actualSphereHomotopySpatialInclusion
  let ι:=C.invFun∘MPCenterSphereChart P i
  have N (t φ:ℝ): ‖r • angularDirection t φ‖=r:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos r0,original_actual_angular_direction_is_unit,mul_one]
  have inR (t φ:ℝ): L (c+r • angularDirection t φ)∈MPregion P:=by
    rw [←mp_actual_true_target_center_sphere_is_same_spatial_chart]
    exact inX _ (N t φ)
  have M (t φ:ℝ):ι (r • angularDirection t φ)=C.invFun (L (c+r • angularDirection t φ)):=
    congrArg C.invFun (mp_actual_true_target_center_sphere_is_same_spatial_chart P i _)
  have E₀:=P.mp_actual_marked_rotated_flux_reads_the_enclosed_positive_poles H.outside C B (-Real.sin θ) (Real.cos θ)
    (fun z Z u v=>(read z Z u v).2) ι c r r0 sep inR M
  have M₀:=P.mp_actual_marked_rotated_flux_reads_the_enclosed_positive_poles H.outside C H.F (Real.cos θ) (Real.sin θ)
    (fun z Z u v=>(read z Z u v).1) ι c r r0 sep inR M
  have K : (∑j:Fin k,if ‖c-P.mpActualEuclideanCenter j‖<r then P.mass j else 0)=P.mass i:=by
    simp only [c,S₀,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact ⟨inX,K ▸ E₀,K ▸ M₀⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_forward_match_identifies_the_one_oriented_dual_and_every_labeled_center_charge
