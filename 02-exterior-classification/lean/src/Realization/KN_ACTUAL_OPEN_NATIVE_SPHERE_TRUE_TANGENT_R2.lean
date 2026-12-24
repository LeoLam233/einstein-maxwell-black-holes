import TOD2_REALIZATION_KN_ACTUAL_NATIVE_OPEN_PRODUCT_VELOCITY
import TOD2_REALIZATION_KN_ACTUAL_FULL_NATIVE_OBSERVATIONS_SMOOTH_R6
import TOD2_REALIZATION_ACTUAL_WROTE_TANGENT_BY_TRUE_SHORT_CURVE_R4

/-! The true native five-row differential on an arbitrary radial
open band lands in the actual sphere tangent at every pole. -/
namespace EMClassification.KNConverse
open Set Function TopologicalSpace ConverseGlue
open scoped Manifold ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
local notation "E" => SpaceTimeModel

theorem kn_actual_five_open_velocity_rows_hit_same_sphere_tangent (U:Opens ℝ) :
    let X:=KNTrueOpenProduct U
    let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀x:X,∀u:TVec x,spatialDot x.2.2.val (knActualNativeOpenVelocity U x u).2=0 := by
  intro X
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ X:=kn_actual_original_carrier_smooth U
  let _ : IsManifold STModel ∞ X:=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  change ∀x:X,∀u:TVec x,_
  intro x u
  obtain ⟨c,C0,C,Cd⟩:=actual_true_written_affine_curve_realizes_the_same_tangent x u
  let m:=fun i:Ix3=>fun t:ℝ=>(c t).2.2.val i
  let J:KNModelVelocity:=knActualNativeOpenVelocity U x u
  have D (i:Ix3) : HasDerivAt (m i) (J.2 i) 0 := by
    let k:=i.succ.succ
    have S : MDifferentiableAt STModel RModel (knGenuineProductObservations U k) (c 0) :=
      ((kn_actual_open_product_observations_smooth_in_same_atlas U k).contMDiffAt).mdifferentiableAt (by simp)
    apply (actual_real_scalar_has_true_manifold_directional_derivative_along_same_curve c
      (knGenuineProductObservations U k) C S).congr_deriv
    rw [C0]
    exact (congrArg (fun v:E=>(show ℝ from mfderiv STModel RModel (knGenuineProductObservations U k) x v)) Cd).trans
      (kn_actual_full_open_velocity_reads_same_observations U x u k).symm
  have eq : (fun t:ℝ=>m 0 t^2+m 1 t^2+m 2 t^2)=(fun _:ℝ=>(1:ℝ)) := by
    funext t
    have S:= (c t).2.2.property
    simpa only [m,spatialDot,Fin.sum_univ_three,←pow_two] using S
  have W := (((D 0).pow 2).add ((D 1).pow 2)).add ((D 2).pow 2)
  change HasDerivAt (fun t=>m 0 t^2+m 1 t^2+m 2 t^2) _ 0 at W
  rw [eq] at W
  have e := W.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  have m0 (i:Ix3) : m i 0=x.2.2.val i := congrArg (fun z:X=>z.2.2.val i) C0
  simp only [m0,show (2:ℕ)-1=1 by decide,pow_one,Nat.cast_ofNat] at e
  change spatialDot x.2.2.val J.2=0
  unfold spatialDot
  rw [Fin.sum_univ_three]
  linarith only [e]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_five_open_velocity_rows_hit_same_sphere_tangent
