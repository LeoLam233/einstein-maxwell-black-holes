import TOD2_REALIZATION_KN_ACTUAL_NATIVE_Q_SPHERE_ALL_NONPOLES_R3
import TOD2_REALIZATION_KN_ACTUAL_Q_EXPLICIT_PENCIL_THROUGH_ROOT_R7
import TOD2_REALIZATION_KN_ACTUAL_Q_METRIC_PULL_SLOT_READ_R2
import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_BUNDLED_METRIC_R2

/-! Read the exact metric and both charge rows in the positive
Cartesian latitude chart, keeping the true native sphere velocity
and the already verified analytic signed pencil. -/
namespace EMClassification.KNConverse
open Set Function Matrix
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

theorem kn_native_Q_sphere_legs_read_exact_azimuth_and_spatial_pair
    (q φ u v p s:ℝ) (Q:q∈Ioo (-1:ℝ) 1) :
    let n:=knActualPositiveLatSphere q φ
    let U:=knActualPositiveLatVelocity q φ u p
    let W:=knActualPositiveLatVelocity q φ v s
    smoothAzimuthSphereForm n U=(1-q^2)*p ∧
    (U 0*W 0+U 1*W 1+U 2*W 2)=u*v/(1-q^2)+(1-q^2)*p*s := by
  intro n U W
  let R:=knActualPositiveLatRadius q
  obtain ⟨R0,R2,_⟩:=kn_original_positive_latitude_radius_and_unit q φ Q
  have R2' : R^2=1-q^2:=R2
  have R0' : R≠0:=R0.ne'
  have H:=Real.sin_sq_add_cos_sq φ
  constructor
  · simp [smoothAzimuthSphereForm,n,U,knActualPositiveLatSphere,knActualPositiveLatVelocity,
      ←show R=knActualPositiveLatRadius q from rfl,-Real.sin_sq_add_cos_sq]
    linear_combination R^2*p*H+p*R2'
  · rw [←R2']
    change ((-q/R)*Real.cos φ*u-R*Real.sin φ*p)*((-q/R)*Real.cos φ*v-R*Real.sin φ*s)+
      ((-q/R)*Real.sin φ*u+R*Real.cos φ*p)*((-q/R)*Real.sin φ*v+R*Real.cos φ*s)+
      (-u)*(-v)=_
    field_simp [R0']
    ring_nf
    linear_combination (q^2*u*v+R^4*p*s)*H+u*v*R2'

theorem kn_native_Q_whole_signed_metric_matches_true_signed_written_rows
    (P:Parameters) (ε:ℝ) (x:SpaceTimeModel) (R0:0<axisRead 1 x)
    (Q:axisRead 2 x∈Ioo (-1:ℝ) 1) (i j:Ix4) :
    let r:=axisRead 1 x
    let q:=axisRead 2 x
    let φ:=axisRead 3 x
    let V:=fun (w:SpaceTimeModel)=>((axisRead 0 w,axisRead 1 w),
      knActualPositiveLatVelocity q φ (axisRead 2 w) (axisRead 3 w))
    knActualWholeSphereSignedBilinear (radialA P r) P.spin (radialDelta P r) ε
      (knActualPositiveLatSphere q φ) (V (eAxis i)) (V (eAxis j))=
      knOriginalSignedQMetric P ε x i j := by
  intro r q φ V
  let A:=radialA P r
  let a:=P.spin
  let Δ:=radialDelta P r
  let n:=knActualPositiveLatSphere q φ
  let S:=1-q^2
  let σ:=sigma P r S
  let B:=fun (k:Ix4)=>V (eAxis k)
  let J:Matrix Ix4 Ix4 ℝ:=1
  have N2:n 2= -q:=rfl
  have NS : 1-(n 2)^2=S := by rw [N2,neg_sq]
  have Sσ : wholeSphereSigma A a n=σ := by unfold wholeSphereSigma;rw [NS];rfl
  have sig : σ≠0 := by
    have sig : σ=r^2+a^2*q^2 := by unfold σ a S sigma radialA;ring
    rw [sig];positivity
  have S0:S≠0 := by
    change 1-q^2≠0
    rw [←(kn_original_positive_latitude_radius_and_unit q φ Q).2.1]
    exact pow_ne_zero _ (kn_original_positive_latitude_radius_and_unit q φ Q).1.ne'
  have JS (k l:Ix4) : axisRead k (eAxis l)=J k l := by simp [axisRead,eAxis,J,Matrix.one_apply]
  have az (k:Ix4) : smoothAzimuthSphereForm n (B k).2=S*J 3 k := by
    have E := (kn_native_Q_sphere_legs_read_exact_azimuth_and_spatial_pair q φ
      (axisRead 2 (eAxis k)) 0 (axisRead 3 (eAxis k)) 0 Q).1
    exact E.trans (congrArg (fun y:ℝ=>S*y) (JS 3 k))
  have dot : (B i).2 0*(B j).2 0+(B i).2 1*(B j).2 1+(B i).2 2*(B j).2 2=
      J 2 i*J 2 j/S+S*J 3 i*J 3 j := by
    have H := (kn_native_Q_sphere_legs_read_exact_azimuth_and_spatial_pair q φ
      (axisRead 2 (eAxis i)) (axisRead 2 (eAxis j)) (axisRead 3 (eAxis i)) (axisRead 3 (eAxis j)) Q).2
    rw [JS,JS,JS,JS] at H
    exact H
  have t (k:Ix4) : (B k).1.1=J 0 k:=JS 0 k
  have dr (k:Ix4) : (B k).1.2=J 1 k:=JS 1 k
  have η (k:Ix4) : wholeSphereKNeta a n (B k)=J 0 k-a*S*J 3 k := by
    unfold wholeSphereKNeta
    rw [t,az]
    ring
  have h := kn_actual_signed_q_metric_reads_pulled_columns P ε x J i j
  have h0 : J.transpose*knOriginalSignedQMetric P ε x*J=knOriginalSignedQMetric P ε x := by
    simp [J]
  change knActualWholeSphereSignedBilinear A a Δ ε n (B i) (B j)=_
  rw [(kn_actual_bundled_whole_sphere_metrics_read_exactly A a Δ ε n (B i) (B j)).2,←h0,h]
  unfold wholeSphereKNSignedCollarMetric wholeSphereKNAngularPart
  dsimp only
  rw [Sσ,dot,t,t,az,az,NS,η,η,dr,dr]
  change _=(-Δ/σ)*(J 0 i-a*S*J 3 i)*(J 0 j-a*S*J 3 j)+
    ε*((J 0 i-a*S*J 3 i)*J 1 j+(J 0 j-a*S*J 3 j)*J 1 i)+
    σ/S*J 2 i*J 2 j+S/σ*(A*J 3 i-a*J 0 i)*(A*J 3 j-a*J 0 j)
  field_simp [sig,S0]
  unfold σ sigma A a
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_native_Q_sphere_legs_read_exact_azimuth_and_spatial_pair
#print axioms EMClassification.KNConverse.kn_native_Q_whole_signed_metric_matches_true_signed_written_rows
