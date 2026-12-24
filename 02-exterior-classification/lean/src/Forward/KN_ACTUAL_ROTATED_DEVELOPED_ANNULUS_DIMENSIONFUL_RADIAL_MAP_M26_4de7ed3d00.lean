import TOD2_FORWARD_KN_ACTUAL_THE_ROUND_DEVELOPING_CONE_AND_THE_FULL_SHIFTED_KN_EXTERIOR_ARE_DIFFEOMORPHIC_IN_ORIGINAL_MASS_UNITS_M26
import integration_tod3.RecoveryActualRoundExteriorDevelopment

/-! Transport the whole shifted developing cone of the physical orbit
to the original-mass KN spatial labels. Its actual center and its one
fixed orthogonal angular basis can be arbitrary. The inverse uses the
positive square-root sheet on the entire open target. -/
namespace EMClassification.Tod3.Recovery
open Set Function Filter Metric KNConverse
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def knActualDevelopedLabelsToPhysicalCartesian (M k d:ℝ) (c:SpaceModel)
    (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (y:SpaceModel):SpaceModel:=
  knActualPhysicalRadialMap (knActualDimensionalConeR M k d) (A (y-c))

def knActualPhysicalCartesianToDevelopedLabels (M k d:ℝ) (c:SpaceModel)
    (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel) (z:SpaceModel):SpaceModel:=
  c+A.symm (knActualPhysicalRadialMap (knActualDevelopedFromDimensionalR M k d) z)

theorem kn_actual_cone_to_KN_with_any_fixed_frame_has_mutual_smooth_maps_and_its_exact_true_radius
    (M k d:ℝ) (m:0<M) (kp:0<k) (d0:0≤d) (c:SpaceModel) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel):
    let f:=knActualDevelopedLabelsToPhysicalCartesian M k d c A
    let g:=knActualPhysicalCartesianToDevelopedLabels M k d c A
    (∀y∈actualRecoveryRadialExterior c (d/k),M*d<‖f y‖ ∧ ‖f y‖=knActualDimensionalConeR M k d (dist y c) ∧
      g (f y)=y ∧ ContDiffAt ℝ ∞ f y) ∧
    ∀z:SpaceModel,M*d<‖z‖→g z∈actualRecoveryRadialExterior c (d/k) ∧ f (g z)=z ∧ ContDiffAt ℝ ∞ g z := by
  intro f g
  obtain ⟨F,G⟩:=kn_actual_the_true_round_cone_supplies_global_smooth_cartesian_maps_in_every_direction M k d m kp d0
  let R:=knActualDimensionalConeR M k d
  let S:=knActualDevelopedFromDimensionalR M k d
  have rd (y:SpaceModel):‖A (y-c)‖=dist y c:=by rw [A.norm_map,dist_eq_norm]
  have sm:ContDiff ℝ ∞ (fun y:SpaceModel=>A (y-c)):=A.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  constructor
  · intro y hy
    have h:d/k<‖A (y-c)‖:=by rw [rd];exact hy
    obtain ⟨far,norm,back,s⟩:=F (A (y-c)) h
    refine ⟨far,norm.trans (congrArg R (rd y)),?_,s.comp y sm.contDiffAt⟩
    change c+A.symm (knActualPhysicalRadialMap S (knActualPhysicalRadialMap R (A (y-c))))=y
    rw [back,A.symm_apply_apply];abel
  · intro z hz
    obtain ⟨far,_,again,s⟩:=G z hz
    have center:g z-c=A.symm (knActualPhysicalRadialMap S z):=by
      change c+A.symm _-c=_
      abel
    refine ⟨?_,?_,contDiffAt_const.add (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp z s)⟩
    · change d/k<dist (g z) c
      rw [dist_eq_norm,center,A.symm.norm_map]
      exact far
    · change knActualPhysicalRadialMap R (A (g z-c))=z
      rw [center,A.apply_symm_apply]
      exact again

def knActualWholeRoundCartesianTransition
    (M k d:ℝ) (m:0<M) (kp:0<k) (d0:0≤d) (c:SpaceModel) (A:SpaceModel≃ₗᵢ[ℝ]SpaceModel):
    OpenPartialHomeomorph SpaceModel SpaceModel := by
  let fs:=(kn_actual_cone_to_KN_with_any_fixed_frame_has_mutual_smooth_maps_and_its_exact_true_radius M k d m kp d0 c A).1
  let gs:=(kn_actual_cone_to_KN_with_any_fixed_frame_has_mutual_smooth_maps_and_its_exact_true_radius M k d m kp d0 c A).2
  exact
    { toPartialEquiv:=
        { toFun:=knActualDevelopedLabelsToPhysicalCartesian M k d c A
          invFun:=knActualPhysicalCartesianToDevelopedLabels M k d c A
          source:=actualRecoveryRadialExterior c (d/k)
          target:={z|M*d<‖z‖}
          map_source':=fun y hy=>(fs y hy).1
          map_target':=fun z hz=>(gs z hz).1
          left_inv':=fun y hy=>(fs y hy).2.2.1
          right_inv':=fun z hz=>(gs z hz).2.1 }
      open_source:=actual_recovery_radial_exterior_open _ _
      open_target:=isOpen_lt continuous_const continuous_norm
      continuousOn_toFun:=fun y hy=>(fs y hy).2.2.2.continuousAt.continuousWithinAt
      continuousOn_invFun:=fun z hz=>(gs z hz).2.2.continuousAt.continuousWithinAt }

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_cone_to_KN_with_any_fixed_frame_has_mutual_smooth_maps_and_its_exact_true_radius
#print axioms EMClassification.Tod3.Recovery.knActualWholeRoundCartesianTransition
