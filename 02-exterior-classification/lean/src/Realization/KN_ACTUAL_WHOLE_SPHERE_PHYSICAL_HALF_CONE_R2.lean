import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_METRIC_AND_POTENTIAL_R4
import TOD2_REALIZATION_KN_SIGNED_COLLAR_TEMPORAL_CROSSING_R3

/-! The whole-sphere true principal null covector, including the polar
axes, is selected by the same signed temporal collar clock. Exact
completion uses its Cartesian 1-form, never division by sin θ. -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

theorem kn_actual_whole_sphere_collar_angular_clock_square
    (A a:ℝ) (n:Fin 3→ℝ) (v:KNModelVelocity)
    (S:(wholeSphereSigma A a n)≠0) :
    let s:=1-(n 2)^2
    let σ:=wholeSphereSigma A a n
    let h:=wholeSphereKNeta a n v
    wholeSphereKNAngularPart A a n v v+2*v.1.1*h=
      (2*A-a^2*s)/σ*h^2+σ*(v.2 0^2+v.2 1^2+v.2 2^2) := by
  intro s σ h
  let W:=smoothAzimuthSphereForm n v.2
  change σ*(v.2 0*v.2 0+v.2 1*v.2 1+v.2 2*v.2 2)+
    a^2*(A+σ)/σ*W*W-a*A/σ*(v.1.1*W+v.1.1*W)+
      a^2*s/σ*v.1.1*v.1.1+2*v.1.1*h=
    (2*A-a^2*s)/σ*h^2+σ*(v.2 0^2+v.2 1^2+v.2 2^2)
  have E : σ=A-a^2*s := rfl
  have F : h=v.1.1-a*W := rfl
  rw [F]
  field_simp [show σ≠0 from S]
  rw [E]
  ring

theorem kn_actual_whole_sphere_future_causal_reads_same_principal_half_cone
    (P:Parameters) (ε r:ℝ) (e:ε^2=1) (R:3*P.M/4<r)
    (n:Fin 3→ℝ) (s1:1-(n 2)^2≤1) (v:KNModelVelocity)
    (future:0<v.1.1-ε*v.1.2)
    (causal:wholeSphereKNSignedCollarMetric (radialA P r) P.spin (radialDelta P r) ε n v v≤0) :
    0≤wholeSphereKNeta P.spin n v := by
  let A:=radialA P r
  let δ:=radialDelta P r
  let s:=1-(n 2)^2
  let σ:=wholeSphereSigma A P.spin n
  let h:=wholeSphereKNeta P.spin n v
  have r0 : 0<r := by linarith only [P.mass_pos,R]
  have id : σ=sigma P r s := rfl
  have σ0 : 0<σ := by
    rw [id]
    unfold sigma radialA
    nlinarith only [sq_pos_of_pos r0,mul_nonneg (sq_nonneg P.spin) (sub_nonneg.mpr s1)]
  have D := (kn_actual_angular_uniform_two_sided_temporal_collar P ε r s e R s1).1
  change (-2*A+δ+P.spin^2*s)/sigma P r s<0 at D
  rw [←id] at D
  have D₀ : 0<2*A-δ-P.spin^2*s := by
    have B := (div_lt_iff₀ σ0).mp D
    linarith only [B]
  have H := kn_actual_whole_sphere_collar_angular_clock_square A P.spin n v σ0.ne'
  change wholeSphereKNAngularPart A P.spin n v v+2*v.1.1*h=
      (2*A-P.spin^2*s)/σ*h^2+σ*(v.2 0^2+v.2 1^2+v.2 2^2) at H
  have Eff : (2*A-P.spin^2*s)/σ*h^2-δ/σ*h^2=(2*A-δ-P.spin^2*s)/σ*h^2 := by
    field_simp [σ0.ne']
    ring
  change 0≤h
  by_contra! inv
  have W : ε*v.1.2<v.1.1 := by linarith only [future]
  have W' : 2*v.1.1*h<ε*(h*v.1.2+h*v.1.2) := by
    nlinarith only [mul_lt_mul_of_neg_right W inv]
  have P₁ := div_pos D₀ σ0
  have P₂ := mul_pos P₁ (sq_pos_of_ne_zero inv.ne)
  have P₃ : 0≤σ*(v.2 0^2+v.2 1^2+v.2 2^2) := by positivity
  change -δ/σ*h*h+ε*(h*v.1.2+h*v.1.2)+wholeSphereKNAngularPart A P.spin n v v≤0 at causal
  rw [mul_assoc,←pow_two,neg_div,neg_mul] at causal
  linarith only [causal,H,Eff,W',P₂,P₃]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_whole_sphere_collar_angular_clock_square
#print axioms EMClassification.KNConverse.kn_actual_whole_sphere_future_causal_reads_same_principal_half_cone

