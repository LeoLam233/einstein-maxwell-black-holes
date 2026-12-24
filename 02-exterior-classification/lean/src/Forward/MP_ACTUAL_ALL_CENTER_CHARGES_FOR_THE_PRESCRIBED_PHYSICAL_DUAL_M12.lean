import TOD2_FORWARD_MP_ACTUAL_ROTATED_FLUX_ON_EACH_NATIVE_MARKED_SPHERE_M12
import TOD2_FORWARD_MP_ACTUAL_ONE_ROTATED_HODGE_FOR_EVERY_MATCHED_ORIGINAL_DOC_M11

/-! The center result for a prescribed single physical dual: it is
the very same B whose outer-end flux will be fixed by the registered
Stokes comparison. No second existential Hodge witness is chosen. -/
namespace EMClassification.MPCenters
open Set Function Filter MeasureTheory Metric Topology TopologicalSpace ConverseGlue Tod3.Recovery Tod4
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
local notation "E" => SpaceTimeModel
variable {k:ℕ}
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_prescribed_forward_dual_gives_each_labeled_center_charge
    (H:ClassificationInput (M:=M) (S:=S)) (P:MPCenters k) (θ:ℝ) (C:ChartDiffeo H.outside (MPregion P))
    (B:MetricField M)
    (read:∀z∈MPregion P,∀u v:E,
      let j:E→L[ℝ]E:=mfderiv STModel STModel C.invFun z
      H.F (C.invFun z) (j u) (j v)=chartB (P.actualMPMarkedPencil (Real.cos θ) (Real.sin θ)) z u v∧
      B (C.invFun z) (j u) (j v)=chartB (P.actualMPMarkedPencil (-Real.sin θ) (Real.cos θ)) z u v) :
    MPPhysicalCenterCharges H P θ C B := by
  classical
  obtain ⟨δ,d0,W⟩:=P.mp_actual_small_labelled_native_spheres_are_same_and_disjoint_from_other_poles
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
#print axioms EMClassification.MPCenters.mp_actual_prescribed_forward_dual_gives_each_labeled_center_charge
