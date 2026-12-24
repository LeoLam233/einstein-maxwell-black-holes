import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_PHYSICAL_METRIC_R7
import TOD2_REALIZATION_KN_ACTUAL_FULL_NATIVE_OBSERVATIONS_SMOOTH_R6
import TOD2_REALIZATION_ACTUAL_CHART_SMOOTH_SCALAR_AND_DIFFERENTIAL_R2
import GEODESIC_ACTUAL_STATIONARY_ACCELERATION_R4
import TOD2_REALIZATION_KN_ACTUAL_DYONIC_PENCIL_TRUE_COLLAR_SHIFT_R4

/-! Every actual exterior tangent pays the true sphere tangency.
It is obtained by differentiating the exact original unit-sphere
constraint, not by projecting a displayed velocity into a new plane. -/
namespace EMClassification.KNConverse
open Set Function
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem kn_actual_five_native_velocity_rows_hit_the_true_sphere_tangent (P:Parameters) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
    let _ : ChartedSpace SpaceTimeModel (KNExteriorCarrier P) :=
      actualLinearReceivingChartedSpace knProductToPublishedModel
    ∀x:KNExteriorCarrier P,∀u:TVec x,
      knNativeSphereTangency x.2.2.val (knActualNativeBLVelocity P x u) := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P) := knActualExteriorProductCharts P
  let _ : ChartedSpace SpaceTimeModel (KNExteriorCarrier P) :=
    actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ (KNExteriorCarrier P) :=
    kn_actual_original_exterior_has_published_four_axis_manifold P
  change ∀x:KNExteriorCarrier P,∀u:TVec x,
    knNativeSphereTangency x.2.2.val (knActualNativeBLVelocity P x u)
  intro x u
  let e:=extChartAt STModel x
  let z:=e x
  let w:=chartForward x x u
  let f:=fun k:Fin 3=>knExteriorGenuineObservations P k.succ.succ∘e.symm
  have xs : x∈e.source := mem_extChartAt_source x
  have zT : z∈e.target := e.map_source xs
  have hz : e.symm z=x := e.left_inv xs
  have hw : chartBackward x x w=u := chartBackward_forward x x xs u
  have B (i:Fin 3) := actual_native_scalar_observable_and_directional_derivative_in_chart
    (knExteriorGenuineObservations P i.succ.succ) (kn_actual_native_observations_smooth_in_published_atlas P i.succ.succ)
    x z w zT
  have D (i:Fin 3) : HasFDerivAt (f i) (fderiv ℝ (f i) z) z :=
    ((B i).1.differentiableAt (by simp)).hasFDerivAt
  have R (i:Fin 3) : fderiv ℝ (f i) z w=(knActualNativeBLVelocity P x u).2 i := by
    have H := (B i).2.2
    change fderiv ℝ (f i) z w=mfderiv STModel RModel (knExteriorGenuineObservations P i.succ.succ)
      (e.symm z) (mfderiv STModel STModel e.symm z w) at H
    rw [hz] at H
    change fderiv ℝ (f i) z w=mfderiv STModel RModel (knExteriorGenuineObservations P i.succ.succ)
      x (chartBackward x x w) at H
    rw [hw] at H
    exact H
  have fx (i:Fin 3) : f i z=x.2.2.val i := by
    change (e.symm z).2.2.val i=_
    rw [hz]
  have all : (fun y=>f 0 y^2+f 1 y^2+f 2 y^2)=(fun _:SpaceTimeModel=>(1:ℝ)) := by
    funext y
    have H:spatialDot (e.symm y).2.2.val (e.symm y).2.2.val=1 := (e.symm y).2.2.property
    change (e.symm y).2.2.val 0^2+(e.symm y).2.2.val 1^2+(e.symm y).2.2.val 2^2=1
    simpa only [spatialDot,Fin.sum_univ_three,←pow_two] using H
  have h := (((D 0).pow 2).add ((D 1).pow 2)).add ((D 2).pow 2)
  have h0 : fderiv ℝ (fun y=>f 0 y^2+f 1 y^2+f 2 y^2) z w=0 := by
    rw [all,(hasFDerivAt_const (c:=(1:ℝ)) z).fderiv,zero_apply]
  change fderiv ℝ (((fun x=>f 0 x^2)+(fun x=>f 1 x^2))+(fun x=>f 2 x^2)) z w=0 at h0
  rw [h.fderiv] at h0
  simp only [add_apply,smul_apply,smul_eq_mul,show (2:ℕ)-1=1 by decide,pow_one,two_nsmul,fx,R] at h0
  change x.2.2.val 0*(knActualNativeBLVelocity P x u).2 0+
    x.2.2.val 1*(knActualNativeBLVelocity P x u).2 1+
    x.2.2.val 2*(knActualNativeBLVelocity P x u).2 2=0
  linarith only [h0]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_five_native_velocity_rows_hit_the_true_sphere_tangent
