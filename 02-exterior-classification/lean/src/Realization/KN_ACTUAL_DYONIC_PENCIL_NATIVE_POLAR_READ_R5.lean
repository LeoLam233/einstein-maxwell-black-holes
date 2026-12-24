import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_DYONIC_PENCIL_R3

/-! The native global two-form is exactly the published Kerr–Newman
pencil on a genuine polar leg. In particular, the sphere term has
the magnetic sign −dx∧dφ with x=cosθ. -/
namespace EMClassification.KNConverse
open Set Function
noncomputable section
set_option autoImplicit false
local notation "E" => KNModelVelocity

theorem kn_native_true_sphere_area_with_exact_polar_leg
    (θ φ dt dr du dp et er eu ep:ℝ) :
    let n:=originalSpherePoint θ φ
    let v:E:=((dt,dr),originalSphereVelocity θ φ du dp)
    let w:E:=((et,er),originalSphereVelocity θ φ eu ep)
    knNativeWedge (knActualVelocitySphere 0) (knActualVelocitySphere 1) v w=
      Real.sin θ*Real.cos θ*(du*ep-eu*dp) ∧
    knNativeSphereArea n v w=Real.sin θ*(du*ep-eu*dp) := by
  intro n v w
  have h₁:=Real.sin_sq_add_cos_sq θ
  have h₂:=Real.sin_sq_add_cos_sq φ
  constructor
  · calc
      _=Real.sin θ*Real.cos θ*(du*ep-eu*dp)*((Real.sin φ)^2+(Real.cos φ)^2) := by
        simp [-Real.sin_sq_add_cos_sq,kn_same_native_wedge_true_evaluation,knActualVelocitySphere,v,w,originalSphereVelocity]
        ring
      _=_ := by rw [h₂,mul_one]
  · calc
      _=Real.sin θ*(du*ep-eu*dp)*((Real.sin θ)^2+(Real.cos θ)^2)*
        ((Real.sin φ)^2+(Real.cos φ)^2) := by
        simp [-Real.sin_sq_add_cos_sq,knNativeSphereArea,kn_same_native_wedge_true_evaluation,knActualVelocitySphere,
          n,v,w,originalSpherePoint,originalSphereVelocity,smul_eq_mul]
        ring
      _=_ := by rw [h₁,h₂,mul_one,mul_one]

theorem kn_native_original_both_pencils_exact_polar_reads
    (a r θ φ dt dr du dp et er eu ep:ℝ) (S0:knNativeSigma a r (Real.cos θ)≠0) :
    let n:=originalSpherePoint θ φ
    let v:E:=((dt,dr),originalSphereVelocity θ φ du dp)
    let w:E:=((et,er),originalSphereVelocity θ φ eu ep)
    let A:=r^2+a^2
    let S:=knNativeSigma a r (Real.cos θ)
    let ζ:=dr*(et-a*(Real.sin θ)^2*ep)-er*(dt-a*(Real.sin θ)^2*dp)
    let ξ:=Real.sin θ*(du*(A*ep-a*et)-eu*(A*dp-a*dt))
    knNativeElectricPencil a r n v w=((r^2-a^2*(Real.cos θ)^2)*ζ+2*a*r*Real.cos θ*ξ)/S^2 ∧
    knNativeMagneticPencil a r n v w=((-2*a*r*Real.cos θ)*ζ+(r^2-a^2*(Real.cos θ)^2)*ξ)/S^2 := by
  intro n v w A S ζ ξ
  have n₂ : n 2=Real.cos θ := rfl
  have v₂ : v.2 2= -Real.sin θ*du := rfl
  have w₂ : w.2 2= -Real.sin θ*eu := rfl
  have etaV : knActualVelocityEta a n v=dt-a*(Real.sin θ)^2*dp := by
    change dt-a*smoothAzimuthSphereForm n v.2=_
    rw [kn_actual_axis_azimuth_is_sphere_polynomial_form θ φ du dp]
    ring
  have etaW : knActualVelocityEta a n w=et-a*(Real.sin θ)^2*ep := by
    change et-a*smoothAzimuthSphereForm n w.2=_
    rw [kn_actual_axis_azimuth_is_sphere_polynomial_form θ φ eu ep]
    ring
  obtain ⟨D,Ω⟩:=kn_native_true_sphere_area_with_exact_polar_leg θ φ dt dr du dp et er eu ep
  change knNativeWedge (knActualVelocitySphere 0) (knActualVelocitySphere 1) v w=_ at D
  change knNativeSphereArea n v w=_ at Ω
  have SS : r^2+a^2*(Real.cos θ)^2≠0 := S0
  have trig : (Real.sin θ)^2=1-(Real.cos θ)^2 := by nlinarith only [Real.sin_sq_add_cos_sq θ]
  have vr : knActualVelocityRadius v=dr := rfl
  have wr : knActualVelocityRadius w=er := rfl
  have vx : knActualVelocitySphere 2 v= -Real.sin θ*du := v₂
  have wx : knActualVelocitySphere 2 w= -Real.sin θ*eu := w₂
  constructor <;>
    simp only [knNativeElectricPencil,knNativeMagneticPencil,knNativeEtaExteriorDerivative,
      _root_.smul_apply,_root_.add_apply,smul_eq_mul,D,Ω] <;>
    simp only [
      kn_same_native_wedge_true_evaluation,etaV,etaW,knNativeElectricWeightDerivative,
      knNativeMagneticWeightDerivative,n₂] <;>
    simp only [_root_.smul_apply,_root_.add_apply,smul_eq_mul,vx,wx,vr,wr] <;>
    dsimp only [ζ,ξ,A,S] <;>
    simp only [knNativeSigma] <;>
    rw [trig] <;>
    field_simp [SS] <;>
    ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_native_true_sphere_area_with_exact_polar_leg
#print axioms EMClassification.KNConverse.kn_native_original_both_pencils_exact_polar_reads
