import TOD2_FORWARD_MP_ACTUAL_REFLECTED_SPATIAL_MARKING_HAS_THE_SIGNED_DYONIC_HODGE_ANGLE_M16
import TOD2_FORWARD_MP_ACTUAL_PUBLIC_MATCH_DETERMINES_ROTATED_NATIVE_PAIRS_M10
import TOD2_NORM_ORIGINAL_GLOBAL_KILLING_SKEW_R2

/-! Complete marked-model equivariance, not just a matrix comparison.
The stationary clock and actual H.g,T,F remain the same; the centers,
chart and the phase are all changed together. In particular the
inverse limiting isometry in the original Euclidean end may have
either handedness, without changing the source target proposition. -/
namespace EMClassification.MPCenters
open Set Function Filter Topology GeodesicPath ConverseGlue Tod4 Tod3.ChartCovariance Tod3.Recovery
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local notation "E" => SpaceTimeModel
variable {k:ℕ}
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M]

theorem mp_actual_two_native_matrix_forms_agree_on_all_the_transformed_columns
    (A B:Cov2) (z w:E) (T:E→L[ℝ]E) (g:A z=(fluxTransferMatrix T).transpose*B w*fluxTransferMatrix T)
    (u v:E) : chartB A z u v=chartB B w (T u) (T v) := by
  apply norm_chartB_eq_bilinear_from_same_axes A z u v ((chartB B w).bilinearComp T T)
  intro i j
  exact (congrArg (fun q:FourMatrix=>q i j) g).trans (fluxTransferMatrix_pair B w T i j)

def mpActualOrthogonallyRemarkMatchingChart (P:MPCenters k) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel)
    (D:Set M) (C:ChartDiffeo D (MPregion P)) : ChartDiffeo D (MPregion (P.mpActualOrthogonallyRelabeledConfiguration A)) := by
  let Q:=P.mpActualOrthogonallyRelabeledConfiguration A
  let T:=mpActualRelabelSpaceTime A
  let U:=mpActualRelabelSpaceTime A.symm
  have l (x:E):U (T x)=x:=mp_actual_orthogonal_spacetime_changes_are_mutual_inverses A x
  have r (x:E):T (U x)=x:=mp_actual_orthogonal_spacetime_changes_are_mutual_inverses A.symm x
  have back (x:E) (X:x∈MPregion Q):U x∈MPregion P:=by
    apply (P.mp_actual_orthogonally_relabelled_regions_are_genuinely_mutual_images A (U x)).1
    rwa [r]
  have st:ContMDiff STModel STModel ∞ T:=contMDiff_iff_contDiff.mpr T.contDiff
  have su:ContMDiff STModel STModel ∞ U:=contMDiff_iff_contDiff.mpr U.contDiff
  refine
   {toFun:=fun y=>T (C.toFun y),invFun:=fun x=>C.invFun (U x),
    mapsTo:=fun _ h=>(P.mp_actual_orthogonally_relabelled_regions_are_genuinely_mutual_images A _).2 (C.mapsTo h),
    mapsInv:=fun x h=>C.mapsInv (back x h),left_inv:=?_,right_inv:=?_,
    smooth:=st.comp_contMDiffOn C.smooth,inv_smooth:=C.inv_smooth.comp su.contMDiffOn (fun _ h=>back _ h)}
  · intro x X
    change C.invFun (U (T (C.toFun x)))=x
    rw [l,C.left_inv X]
  · intro x X
    change T (C.toFun (C.invFun (U x)))=x
    rw [C.right_inv (back _ X),r]

variable {S:Type*} [IsManifold STModel ∞ M] [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem mp_actual_same_physical_exterior_rematches_after_orthogonal_relabeling_of_any_handedness
    (H:ClassificationInput (M:=M) (S:=S)) (P:MPCenters k) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel)
    (α θ:ℝ) (C:ChartDiffeo H.outside (MPregion P)) (m:MatchesMPInAt H P α θ C) :
    MatchesMPInAt H (P.mpActualOrthogonallyRelabeledConfiguration A) α (mpActualOrthogonalRemarkAngle A θ)
      (P.mpActualOrthogonallyRemarkMatchingChart A H.outside C) := by
  let Q:=P.mpActualOrthogonallyRelabeledConfiguration A
  let θ':=mpActualOrthogonalRemarkAngle A θ
  let T:=mpActualRelabelSpaceTime A
  let C':=P.mpActualOrthogonallyRemarkMatchingChart A H.outside C
  refine ⟨m.1,?_⟩
  intro x X
  let z:=C.toFun x
  let j:=mfderiv STModel STModel C.toFun x
  let j':=mfderiv STModel STModel C'.toFun x
  have dx:MDifferentiableAt STModel STModel C.toFun x:=(C.smooth.contMDiffAt (H.actualOutside_isOpen.mem_nhds X)).mdifferentiableAt (by simp)
  have dt:MDifferentiableAt STModel STModel T z:=mdifferentiableAt_iff_differentiableAt.mpr T.differentiableAt
  have d:mfderiv STModel STModel T z=T:=mfderiv_eq_fderiv.trans T.hasFDerivAt.fderiv
  have chain (v:E):j' v=T (j v):=
    (mfderiv_comp_apply x dt dx v).trans (congrArg (fun a:E→L[ℝ]E=>a (j v)) d)
  have axis:T (eAxis 0)=eAxis 0:=by
    change (1:ℝ) • eAxis 0+actualSphereHomotopySpatialInclusion (A (actualSingleCoulombSpatialProjection (eAxis 0)))=eAxis 0
    rw [(mp_actual_one_pole_spatial_projection_slots 0).1,map_zero,map_zero,add_zero,one_smul]
  have zO:z∈MPregion P:=C.mapsTo X
  have zN:T z∈MPregion Q:=(P.mp_actual_orthogonally_relabelled_regions_are_genuinely_mutual_images A z).2 zO
  have g:= (P.mp_actual_orthogonal_time_preserving_change_pulls_both_native_matrices_back A z zO).1
  have f:=P.mp_actual_signed_orthogonal_remarking_pulls_the_true_dyonic_field_back A θ z zO
  have r (u v:E):=P.mp_actual_marked_public_model_on_same_original_region zO (j u) (j v) (Real.cos θ) (Real.sin θ)
  have n (u v:E):=Q.mp_actual_marked_public_model_on_same_original_region zN (T (j u)) (T (j v)) (Real.cos θ') (Real.sin θ')
  refine ⟨(chain (α • H.T x)).trans ((congrArg T (m.2 x X).1).trans axis),?_,?_⟩
  · intro u v
    change H.g x u v=matrixBilinear (MPmatrix Q false (T z)) (j' u) (j' v)
    rw [chain,chain]
    exact ((m.2 x X).2.1 u v).trans ((r u v).1.trans ((mp_actual_two_native_matrix_forms_agree_on_all_the_transformed_columns
      P.actualMPFullNativeMetric Q.actualMPFullNativeMetric z (T z) T g _ _).trans (n u v).1.symm))
  · intro u v
    change H.F x u v=Real.cos θ'*matrixBilinear (MPmatrix Q true (T z)) (j' u) (j' v)+
      Real.sin θ'*matrixBilinear (hodgeTwo (MPmatrix Q false) (MPmatrix Q true) (T z)) (j' u) (j' v)
    rw [chain,chain]
    exact ((m.2 x X).2.2 u v).trans ((r u v).2.trans ((mp_actual_two_native_matrix_forms_agree_on_all_the_transformed_columns
      _ _ z (T z) T f _ _).trans (n u v).2.symm))
end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_same_physical_exterior_rematches_after_orthogonal_relabeling_of_any_handedness
