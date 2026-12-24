import TOD2_REALIZATION_KN_ACTUAL_SQUARE_IS_PUBLISHED_MODEL_R3
import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_DYONIC_PENCIL_R3
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_PHYSICAL_METRIC_R7

/-! The public formulas for metric and unit electric form are the
same actual native BL fields, in every embedded angular velocity
and at both poles. -/
namespace EMClassification.KNConverse
open Set Function
open scoped ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def knActualPublicSlot (v:KNModelVelocity):KNParameters.Slot := (v.1.1,v.1.2,v.2)

theorem kn_actual_native_unit_Electric_is_exact_public_raw_form
    (P:KNParameters) (x:P.Point) (u v:KNModelVelocity) :
    knNativeElectricPencil P.spin x.2.1.val x.2.2.val u v=
      P.unitElectricRaw x (knActualPublicSlot u) (knActualPublicSlot v) := by
  let r:=x.2.1.val
  let n:=x.2.2.val
  let a:=P.spin
  let S:=P.sigma r n
  have Rr : 0<r:=P.mass_pos.trans ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans_lt x.2.1.property)
  have S₀:0<S:=by unfold S KNParameters.sigma;exact add_pos_of_pos_of_nonneg (sq_pos_of_pos Rr) (by positivity)
  have σ : knNativeSigma a r (n 2)=S:=rfl
  have d (w:KNModelVelocity):
      knNativeElectricWeightDerivative a r (n 2) w=
      -(S*w.1.2-r*(2*r*w.1.2+2*a^2*n 2*w.2 2))/S^2:=by
    simp [knNativeElectricWeightDerivative,σ,knActualVelocityRadius,knActualVelocitySphere,smul_eq_mul]
    change ((r^2-a^2*(n 2)^2)/S^2)*w.1.2+((2*r*a^2*n 2)/S^2)*w.2 2=_
    field_simp [S₀.ne']
    unfold S KNParameters.sigma a
    ring
  have h (w:KNModelVelocity):
      knActualVelocityEta a n w=w.1.1-a*KNParameters.axisForm n w.2:=by
    rfl
  unfold knNativeElectricPencil
  simp only [add_apply,smul_apply,smul_eq_mul,kn_same_native_wedge_true_evaluation]
  change knNativeElectricWeightDerivative a r (n 2) u*knActualVelocityEta a n v-
    knNativeElectricWeightDerivative a r (n 2) v*knActualVelocityEta a n u+
    (-r/knNativeSigma a r (n 2))*knNativeEtaExteriorDerivative a u v=_
  rw [d,d,h,h,σ]
  simp [knNativeEtaExteriorDerivative,kn_same_native_wedge_true_evaluation,knActualVelocitySphere,
    knActualPublicSlot,KNParameters.unitElectricRaw,S,a,n,r]
  ring

theorem kn_actual_native_BL_bilinear_is_exact_public_metric
    (P:KNParameters) (x:P.Point) (u v:KNModelVelocity) :
    knActualWholeSphereExteriorBilinear (radialA P.toPhysicalConverse x.2.1.val) P.spin
      (radialDelta P.toPhysicalConverse x.2.1.val) x.2.2.val u v=
        P.metric x (knActualPublicSlot u) (knActualPublicSlot v) := by
  let r:=x.2.1.val
  let n:=x.2.2.val
  let a:=P.spin
  let A:=r^2+a^2
  let D:=radialDelta P.toPhysicalConverse r
  let S:=P.sigma r n
  have E₀:radialA P.toPhysicalConverse r=A:=rfl
  have D₀:D=P.delta r:=P.actual_converse_has_published_delta r
  have S₁:wholeSphereSigma A a n=S:=by unfold S wholeSphereSigma A KNParameters.sigma a;ring
  have Rr : 0<r:=P.mass_pos.trans ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans_lt x.2.1.property)
  have S₀:0<S:=by unfold S KNParameters.sigma;exact add_pos_of_pos_of_nonneg (sq_pos_of_pos Rr) (by positivity)
  have U:A-D=2*P.mass*r-P.qsq:=by rw [D₀];unfold KNParameters.delta A a;ring
  change knActualWholeSphereExteriorBilinear A a D n u v=_
  rw [(kn_actual_bundled_whole_sphere_metrics_read_exactly A a D 1 n u v).1]
  unfold wholeSphereKNExteriorMetric wholeSphereKNAngularPart wholeSphereKNeta
  rw [S₁]
  change (-D)/S*(u.1.1-a*KNParameters.axisForm n u.2)*(v.1.1-a*KNParameters.axisForm n v.2)+
    S/D*u.1.2*v.1.2+(S*(u.2 0*v.2 0+u.2 1*v.2 1+u.2 2*v.2 2)+
    a^2*(A+S)/S*KNParameters.axisForm n u.2*KNParameters.axisForm n v.2-
    a*A/S*(u.1.1*KNParameters.axisForm n v.2+v.1.1*KNParameters.axisForm n u.2)+
    a^2*(1-(n 2)^2)/S*u.1.1*v.1.1)=_
  have spatial:spatialDot u.2 v.2=u.2 0*v.2 0+u.2 1*v.2 1+u.2 2*v.2 2:=by
    simp only [spatialDot,Fin.sum_univ_three,add_assoc]
  unfold KNParameters.metric knActualPublicSlot
  dsimp only
  rw [spatial,←D₀,←U]
  change _=((a^2*(1-(n 2)^2)-D)/S)*u.1.1*v.1.1+
    S/D*u.1.2*v.1.2+S*(u.2 0*v.2 0+u.2 1*v.2 1+u.2 2*v.2 2)-
    (a*(A-D)/S)*(u.1.1*KNParameters.axisForm n v.2+v.1.1*KNParameters.axisForm n u.2)+
    (a^2*(A+S-D)/S)*KNParameters.axisForm n u.2*KNParameters.axisForm n v.2
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_unit_Electric_is_exact_public_raw_form
#print axioms EMClassification.KNConverse.kn_actual_native_BL_bilinear_is_exact_public_metric
