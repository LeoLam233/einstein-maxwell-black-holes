import TOD2_REALIZATION_MP_ACTUAL_EUCLIDEAN_FINITE_POLE_HARMONICITY_R3
import TOD2_REALIZATION_MP_ACTUAL_PUBLISHED_MODEL_MATCHES_NATIVE_SAME_FIELDS_R9
import TOD2_REALIZATION_ACTUAL_COORDINATE_SPHERE_FLUX_FROM_SAME_NATIVE_CHART_R9
import integration_tod3.RecoveryActualGreenSphereFamilies
import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_NATIVE_STATIONARY_CARTESIAN_PRODUCT
import TOD2_REALIZATION_MP_ACTUAL_NATIVE_CUT_SMOOTH_EUCLIDEAN_GRAPH_R3

/-! The exact original coordinate spheres retain their physical
labels. A small sphere encloses precisely its own true center,
and all sufficiently remote transverse spheres enclose all centers. -/
namespace EMClassification.MPCenters
open Set Function Filter MeasureTheory Metric ConverseGlue Tod3.Recovery
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_true_spatial_insertion_reads_same_selected_cartesian
    (P:MPCenters k) (x:SpaceModel) (w:P.Exterior) (W:w.val=WithLp.ofLp x) :
    actualSphereHomotopySpatialInclusion x=
      (P.mpActualOriginalNativeCartesianStationaryProduct (0,w)).val := by
  change actualSphereHomotopySpatialInclusion x=actualMPAssembleCartesian (0,w.val)
  have H:=actual_mp_assemble_cartesian_reads_both_true_coordinates (0,w.val)
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · change (0:ℝ)=axisRead 0 (actualMPAssembleCartesian (0,w.val))
    exact H.1.symm
  · change x j=normMPNativeSpatialProjection (actualMPAssembleCartesian (0,w.val)) j
    exact (congrFun (H.2.trans W) j).symm

theorem mp_actual_true_target_center_sphere_is_same_spatial_chart
    (P:MPCenters k) (i:Fin k) (x:SpaceModel) :
    MPCenterSphereChart P i x=actualSphereHomotopySpatialInclusion (P.mpActualEuclideanCenter i+x) := by
  ext a
  fin_cases a <;> rfl

theorem mp_actual_native_spatial_insertion_in_true_region_iff
    (P:MPCenters k) (x:SpaceModel) :
    actualSphereHomotopySpatialInclusion x∈MPregion P↔∀i,x≠P.mpActualEuclideanCenter i := by
  unfold MPregion
  constructor
  · intro H i I
    apply H i
    ext a
    exact congrArg (fun u:SpaceModel=>u a) I
  · intro H i I
    apply H i
    ext a
    exact congrArg (fun u:Spatial=>u a) I

theorem mp_actual_small_labelled_native_spheres_are_same_and_disjoint_from_other_poles
    (P:MPCenters k) :
    ∃ δ > 0, ∀ (i : Fin k) (r : ℝ), (0 < r) → (r < δ) →
      (∀v:SpaceModel,‖v‖=r→MPCenterSphereChart P i v∈MPregion P)∧
      (∀j:Fin k,r≠‖P.mpActualEuclideanCenter i-P.mpActualEuclideanCenter j‖)∧
      ∀j:Fin k,‖P.mpActualEuclideanCenter i-P.mpActualEuclideanCenter j‖<r↔j=i := by
  let p:=P.mpActualEuclideanCenter
  have inj:Injective p:=fun _ _ X=>P.distinct (congrArg (fun u:SpaceModel=>WithLp.ofLp u) X)
  obtain ⟨δ,d0,U⟩:=actual_MP_finite_center_separation p inj
  refine ⟨δ,d0,?_⟩
  intro i r R Rδ
  have sep (j:Fin k) (J:j≠i):r<‖p i-p j‖:=by
    rw [←dist_eq_norm]
    exact (Rδ.trans_le (show δ≤8*δ by linarith only [d0])).trans_le (U i j J.symm)
  constructor
  · intro v V
    rw [mp_actual_true_target_center_sphere_is_same_spatial_chart,mp_actual_native_spatial_insertion_in_true_region_iff]
    intro j J
    have H : ‖p i-p j‖=r:=by
      change p i+v=p j at J
      have T:p i-p j= -v:=by rw [←J]; abel
      rw [T,norm_neg,V]
    by_cases K:j=i
    · subst j
      rw [sub_self,norm_zero] at H
      exact R.ne' H.symm
    · exact (sep j K).ne H.symm
  constructor
  · intro j
    by_cases K:j=i
    · subst j
      rw [sub_self,norm_zero]
      exact R.ne'
    · exact (sep j K).ne
  · intro j
    constructor
    · intro J
      by_contra K
      exact (not_lt_of_ge (sep j K).le) J
    · rintro rfl
      simpa only [sub_self,norm_zero] using R

theorem mp_actual_large_native_spheres_enclose_all_same_original_poles
    (P:MPCenters k) :
    ∃R>0,∀r>R, (∀j:Fin k,‖(0:SpaceModel)-P.mpActualEuclideanCenter j‖<r)∧
      ∀x:SpaceModel,‖x‖=r→actualSphereHomotopySpatialInclusion x∈MPregion P := by
  let p:=P.mpActualEuclideanCenter
  let R:=1+∑i:Fin k,‖p i‖
  refine ⟨R,add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun _ _=>norm_nonneg _)),?_⟩
  intro r X
  have A (i:Fin k):‖p i‖≤R:=
    (Finset.single_le_sum (f:=fun j:Fin k=>‖p j‖) (fun _ _=>norm_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨fun i=>by simpa only [zero_sub,norm_neg] using (A i).trans_lt X,?_⟩
  intro x xx
  rw [mp_actual_native_spatial_insertion_in_true_region_iff]
  intro j H
  exact ((A j).trans_lt X).ne ((congrArg norm H).symm.trans xx)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_true_spatial_insertion_reads_same_selected_cartesian
#print axioms EMClassification.MPCenters.mp_actual_small_labelled_native_spheres_are_same_and_disjoint_from_other_poles
#print axioms EMClassification.MPCenters.mp_actual_large_native_spheres_enclose_all_same_original_poles
