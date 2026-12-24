import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_DYONIC_PENCIL_R3
import TOD2_REALIZATION_KN_ACTUAL_GLOBAL_AXIAL_ROTATION

/-! Exact whole-sphere metric and Faraday invariance for the same
fixed-axis rotation on both the point and its original tangent.
The algebra is uniform at the two poles and across Δ=0. -/
namespace EMClassification.KNConverse
open Set Function
open scoped BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => KNModelVelocity

def knNativeRotateVelocity (φ:ℝ) (u:E) : E := (u.1,knActualAxialRotation φ u.2)

theorem kn_native_genuine_rotation_preserves_true_azimuth_and_Euclidean_pair
    (φ:ℝ) (n w:Fin 3→ℝ) :
    smoothAzimuthSphereForm (knActualAxialRotation φ n) (knActualAxialRotation φ w)=
      smoothAzimuthSphereForm n w ∧
    spatialDot (knActualAxialRotation φ n) (knActualAxialRotation φ w)=spatialDot n w := by
  have R:=Real.sin_sq_add_cos_sq φ
  constructor
  · calc
      _=smoothAzimuthSphereForm n w*(Real.sin φ^2+Real.cos φ^2) := by
        simp [-Real.sin_sq_add_cos_sq,knActualAxialRotation,smoothAzimuthSphereForm]
        ring
      _=_ := by rw [R,mul_one]
  · calc
      _=(n 0*w 0+n 1*w 1)*(Real.sin φ^2+Real.cos φ^2)+n 2*w 2 := by
        simp [-Real.sin_sq_add_cos_sq,knActualAxialRotation,spatialDot,Fin.sum_univ_three]
        ring
      _=_ := by simp [R,spatialDot,Fin.sum_univ_three]

theorem kn_native_genuine_rotation_preserves_true_sphere_and_Deta_two_forms
    (φ a:ℝ) (n:Fin 3→ℝ) (u v:E) :
    let R:=knNativeRotateVelocity φ
    knNativeSphereArea (knActualAxialRotation φ n) (R u) (R v)=knNativeSphereArea n u v∧
    knNativeEtaExteriorDerivative a (R u) (R v)=knNativeEtaExteriorDerivative a u v := by
  intro R
  have C:=Real.sin_sq_add_cos_sq φ
  constructor
  · calc
      _=knNativeSphereArea n u v*(Real.sin φ^2+Real.cos φ^2) := by
        simp [-Real.sin_sq_add_cos_sq,R,knNativeRotateVelocity,knNativeSphereArea,
          kn_same_native_wedge_true_evaluation,knActualVelocitySphere,knActualAxialRotation,smul_eq_mul]
        ring
      _=_ := by rw [C,mul_one]
  · calc
      _=knNativeEtaExteriorDerivative a u v*(Real.sin φ^2+Real.cos φ^2) := by
        simp [-Real.sin_sq_add_cos_sq,R,knNativeRotateVelocity,knNativeEtaExteriorDerivative,
          kn_same_native_wedge_true_evaluation,knActualVelocitySphere,knActualAxialRotation,smul_eq_mul]
        ring
      _=_ := by rw [C,mul_one]

theorem kn_native_genuine_fixed_axial_rotation_preserves_all_true_model_fields
    (A a Δ ε r Qe Qm φ:ℝ) (n:Fin 3→ℝ) (u v:E) :
    let n':=knActualAxialRotation φ n
    let R:=knNativeRotateVelocity φ
    knActualWholeSphereExteriorBilinear A a Δ n' (R u) (R v)=
      knActualWholeSphereExteriorBilinear A a Δ n u v ∧
    knActualWholeSphereSignedBilinear A a Δ ε n' (R u) (R v)=
      knActualWholeSphereSignedBilinear A a Δ ε n u v ∧
    knNativeDyonicPencil a r Qe Qm n' (R u) (R v)=knNativeDyonicPencil a r Qe Qm n u v := by
  intro n' R
  have N : n' 2=n 2 := rfl
  have Nσ : wholeSphereSigma A a n'=wholeSphereSigma A a n := by unfold wholeSphereSigma; rw [N]
  have t (w:E) : (R w).1.1=w.1.1:=rfl
  have rr (w:E) : (R w).1.2=w.1.2:=rfl
  have L (w:E) : knActualVelocityRadius (R w)=knActualVelocityRadius w:=rfl
  have X (w:E) : knActualVelocitySphere 2 (R w)=knActualVelocitySphere 2 w:=rfl
  have az (w:E) : smoothAzimuthSphereForm n' (R w).2=smoothAzimuthSphereForm n w.2 :=
    (kn_native_genuine_rotation_preserves_true_azimuth_and_Euclidean_pair φ n w.2).1
  have eta (w:E) : wholeSphereKNeta a n' (R w)=wholeSphereKNeta a n w := by
    unfold wholeSphereKNeta
    rw [t,az]
  have bEt (w:E) : knActualVelocityEta a n' (R w)=knActualVelocityEta a n w := eta w
  have W : (R u).2 0*(R v).2 0+(R u).2 1*(R v).2 1+(R u).2 2*(R v).2 2=
      u.2 0*v.2 0+u.2 1*v.2 1+u.2 2*v.2 2 := by
    simpa only [R,knNativeRotateVelocity,spatialDot,Fin.sum_univ_three] using
      (kn_native_genuine_rotation_preserves_true_azimuth_and_Euclidean_pair φ u.2 v.2).2
  have Ang : wholeSphereKNAngularPart A a n' (R u) (R v)=wholeSphereKNAngularPart A a n u v := by
    unfold wholeSphereKNAngularPart
    dsimp only
    rw [Nσ,W,az,az,t,t,N]
  have bil (n:Fin 3→ℝ) (u v:E) :=
    kn_actual_bundled_whole_sphere_metrics_read_exactly A a Δ ε n u v
  obtain ⟨Ω,D⟩:=kn_native_genuine_rotation_preserves_true_sphere_and_Deta_two_forms φ a n u v
  change knNativeSphereArea n' (R u) (R v)=_ at Ω
  change knNativeEtaExteriorDerivative a (R u) (R v)=_ at D
  refine ⟨?_,?_,?_⟩
  · rw [(bil n' (R u) (R v)).1,(bil n u v).1]
    unfold wholeSphereKNExteriorMetric
    dsimp only
    rw [Nσ,eta,eta,rr,rr,Ang]
  · rw [(bil n' (R u) (R v)).2,(bil n u v).2]
    unfold wholeSphereKNSignedCollarMetric
    dsimp only
    rw [Nσ,eta,eta,rr,rr,Ang]
  · simp only [knNativeDyonicPencil,knNativeElectricPencil,knNativeMagneticPencil,
      knNativeElectricWeightDerivative,knNativeMagneticWeightDerivative,_root_.add_apply,_root_.smul_apply,
      smul_eq_mul,kn_same_native_wedge_true_evaluation,bEt,N,L,X,Ω,D]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_native_genuine_rotation_preserves_true_azimuth_and_Euclidean_pair
#print axioms EMClassification.KNConverse.kn_native_genuine_rotation_preserves_true_sphere_and_Deta_two_forms
#print axioms EMClassification.KNConverse.kn_native_genuine_fixed_axial_rotation_preserves_all_true_model_fields
