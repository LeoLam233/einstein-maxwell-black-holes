import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_BUNDLED_METRIC_R2
import TOD2_REALIZATION_KN_ACTUAL_AXIAL_COMPACT_SPEED_R6

/-! The true zero-angular-momentum observer on the whole KN sphere
is dual to the original BL time, with the exact negative lapse.
This works at the axis, where an azimuth coordinate is singular. -/
namespace EMClassification.KNConverse
open Set Function
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3800
set_option maxHeartbeats 1200000

private theorem sameObserverClockReducedAlgebra (a A D s t α:ℝ)
    (hS:A-a^2*s≠0) (hB:A^2-a^2*D*s≠0) :
    let S:=A-a^2*s
    let B:=A^2-a^2*D*s
    let w:=a*(A-D)/B
    ((-D)/S*(t-a*α)*(1-a*(w*s))+
      (S*(w*α)+a^2*(A+S)/S*α*(w*s)-a*A/S*(t*(w*s)+α)+a^2*s/S*t)) =
      (-(D*S/B))*t := by
  intro S B w
  have S0 : S≠0 := hS
  have B0 : B≠0 := hB
  have Se : S=A-a^2*s := rfl
  have Be : B=A^2-a^2*D*s := rfl
  have wB : w*B=a*(A-D) := div_mul_cancel₀ _ B0
  have az : a*(D-A)+w*B=0 := by rw [wB];ring
  have tm : -D+a^2*s-a*w*s*(A-D)=(-D)*S^2/B := by
    apply (eq_div_iff B0).mpr
    calc
      _=(-D+a^2*s)*B-a*s*(A-D)*(w*B) := by ring
      _=_ := by rw [wB,Se,Be];ring
  calc
    _=S⁻¹*((-D+a^2*s-a*w*s*(A-D))*t+(a*(D-A)+w*B)*α) := by
      have Bshape : B=S^2+a^2*(A+S-D)*s := by rw [Be,Se];ring
      rw [Bshape]
      field_simp [S0]
      ring
    _=_ := by
      rw [tm,az,zero_mul,add_zero]
      have M : S⁻¹*S=1 := inv_mul_cancel₀ S0
      simp only [div_eq_mul_inv]
      calc
        _=(S⁻¹*S)*(((-D)*S)*B⁻¹*t) := by ring
        _=_ := by rw [M,one_mul];ring

def knActualBLObserverSlots (P:Parameters) (r:ℝ) (n:Fin 3→ℝ) : KNModelVelocity :=
  ((1,0),fun i=>horizonShift P r (actualAxisSquare n)*actualAxisTangent n i)

theorem kn_actual_BL_observer_is_true_negative_clock_pairing
    (P:Parameters) (r:ℝ) (n:Fin 3→ℝ) (v:KNModelVelocity)
    (N:actualSphereSquare n=1) (hr:outer P<r) :
    let s:=actualAxisSquare n
    let a:=radialA P r
    let δ:=radialDelta P r
    let K:=δ*sigma P r s/azimuthB P r s
    0<K ∧
    knActualWholeSphereExteriorBilinear a P.spin δ n v (knActualBLObserverSlots P r n)=-K*v.1.1 := by
  intro s a δ K
  have s0 : 0≤s := by unfold s actualAxisSquare;positivity
  have s1 : s≤1 := by unfold s actualAxisSquare;unfold actualSphereSquare at N
                      nlinarith only [N,sq_nonneg (n 2)]
  obtain ⟨r0,d0,sp,bp,_⟩ := kn_original_bl_exterior_positivity_and_radial_cap P r s hr s0 s1
  have S0 := (sq_pos_of_pos r0).trans_le sp
  have B0 := (pow_pos r0 4).trans_le bp
  refine ⟨div_pos (mul_pos d0 S0) B0,?_⟩
  rw [(kn_actual_bundled_whole_sphere_metrics_read_exactly a P.spin δ 1 n v
    (knActualBLObserverSlots P r n)).1]
  have E : 1-n 2^2=s := by
    unfold s actualAxisSquare
    unfold actualSphereSquare at N
    linarith only [N]
  let U:=knActualBLObserverSlots P r n
  let w:=horizonShift P r s
  let α:=smoothAzimuthSphereForm n v.2
  have Ut : U.1.1=1 := rfl
  have Ur : U.1.2=0 := rfl
  have Uz : smoothAzimuthSphereForm n U.2=w*s := by
    unfold U knActualBLObserverSlots w s actualAxisTangent smoothAzimuthSphereForm actualAxisSquare
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  have Ud : v.2 0*U.2 0+v.2 1*U.2 1+v.2 2*U.2 2=w*α := by
    change v.2 0*(w*(-n 1))+v.2 1*(w*n 0)+v.2 2*(w*0)=w*(n 0*v.2 1-n 1*v.2 0)
    ring
  have eqS : wholeSphereSigma a P.spin n=sigma P r s := by
    rw [wholeSphereSigma,E]
    rfl
  change wholeSphereKNExteriorMetric a P.spin δ n v U = -K*v.1.1
  simp only [wholeSphereKNExteriorMetric,wholeSphereKNAngularPart,wholeSphereKNeta,
    Ut,Ur,Uz,Ud,eqS,E,mul_zero,add_zero,one_mul,mul_one]
  exact sameObserverClockReducedAlgebra P.spin a δ s v.1.1 α S0.ne' B0.ne'

theorem kn_actual_BL_same_observer_causes_clock_order
    (P:Parameters) (r:ℝ) (n:Fin 3→ℝ) (v:KNModelVelocity)
    (N:actualSphereSquare n=1) (hr:outer P<r)
    (H:knActualWholeSphereExteriorBilinear (radialA P r) P.spin (radialDelta P r)
      n v (knActualBLObserverSlots P r n)<0) : 0<v.1.1 := by
  obtain ⟨h,E⟩:=kn_actual_BL_observer_is_true_negative_clock_pairing P r n v N hr
  rw [E] at H
  have Q : 0<(radialDelta P r * sigma P r (actualAxisSquare n) / azimuthB P r (actualAxisSquare n))*v.1.1 := by
    simpa only [neg_mul,neg_neg] using neg_pos.mpr H
  exact pos_of_mul_pos_right Q h.le

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_BL_observer_is_true_negative_clock_pairing
#print axioms EMClassification.KNConverse.kn_actual_BL_same_observer_causes_clock_order
