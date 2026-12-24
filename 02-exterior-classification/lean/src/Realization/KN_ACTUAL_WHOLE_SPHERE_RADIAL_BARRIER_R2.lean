import TOD2_REALIZATION_KN_ACTUAL_WHOLE_SPHERE_PHYSICAL_HALF_CONE_R2

/-! The original signed Kerr–Newman radial barrier on the whole
sphere, including the Cartesian polar charts. Neither the causal
cone nor the equality direction is taken from a singular azimuth. -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

theorem kn_actual_whole_sphere_real_angular_square_nonnegative
    (A a:ℝ) (n:Fin 3→ℝ) (v:KNModelVelocity)
    (N:n 0^2+n 1^2=1-n 2^2) (S:0<wholeSphereSigma A a n) :
    0≤wholeSphereKNAngularPart A a n v v := by
  let s:=1-n 2^2
  let σ:=wholeSphereSigma A a n
  let w:=smoothAzimuthSphereForm n v.2
  let d:=v.1.1
  let Q:=v.2 0^2+v.2 1^2+v.2 2^2
  have Ns : n 0^2+n 1^2=s := N
  have s0 : 0≤s := Ns ▸ (show 0≤n 0^2+n 1^2 by positivity)
  have angular : wholeSphereKNAngularPart A a n v v=
      σ*Q+a^2*(A+σ)/σ*w*w-a*A/σ*(d*w+d*w)+a^2*s/σ*d*d := by
    unfold wholeSphereKNAngularPart
    dsimp only [Q,s,σ,w,d]
    simp only [pow_two]
  by_cases Z:s=0
  · have n0 : n 0=0 := by nlinarith only [Ns,Z,sq_nonneg (n 1)]
    have n1 : n 1=0 := by nlinarith only [Ns,Z,sq_nonneg (n 0)]
    have w0 : w=0 := by simp [w,smoothAzimuthSphereForm,n0,n1]
    rw [angular,w0,Z]
    simp only [mul_zero,zero_mul,add_zero,sub_zero,zero_div]
    exact mul_nonneg S.le (by unfold Q;positivity)
  · have sP : 0<s := lt_of_le_of_ne s0 (Ne.symm Z)
    have cs : s*Q-w^2=(n 0*v.2 0+n 1*v.2 1)^2+s*v.2 2^2 := by
      unfold Q w smoothAzimuthSphereForm
      rw [←Ns]
      ring
    have C : 0≤s*Q-w^2 := by rw [cs];positivity
    have W : σ*s*wholeSphereKNAngularPart A a n v v=
        σ^2*(s*Q-w^2)+(A*w-a*s*d)^2 := by
      rw [angular]
      field_simp [show σ≠0 from S.ne']
      have E : σ=A-a^2*s := rfl
      rw [E]
      ring
    have goal : 0≤(σ*s)*wholeSphereKNAngularPart A a n v v := by
      rw [W]
      exact add_nonneg (mul_nonneg (sq_nonneg _) C) (sq_nonneg _)
    exact nonneg_of_mul_nonneg_right goal (mul_pos S sP)

theorem kn_actual_whole_sphere_future_causal_radial_barrier
    (P:Parameters) (ε r:ℝ) (e:ε^2=1) (R:3*P.M/4<r)
    (n:Fin 3→ℝ) (N:n 0^2+n 1^2=1-n 2^2) (v:KNModelVelocity)
    (future:0<v.1.1-ε*v.1.2)
    (causal:wholeSphereKNSignedCollarMetric (radialA P r) P.spin (radialDelta P r) ε n v v≤0) :
    ε*v.1.2≤radialDelta P r/(2*wholeSphereSigma (radialA P r) P.spin n)*
      wholeSphereKNeta P.spin n v := by
  let A:=radialA P r
  let δ:=radialDelta P r
  let σ:=wholeSphereSigma A P.spin n
  let h:=wholeSphereKNeta P.spin n v
  let J:=wholeSphereKNAngularPart A P.spin n v v
  let Q:=v.2 0^2+v.2 1^2+v.2 2^2
  have r0 : 0<r := by linarith only [P.mass_pos,R]
  have S : 0<σ := by
    unfold σ wholeSphereSigma A radialA
    nlinarith only [sq_pos_of_pos r0,mul_nonneg (sq_nonneg P.spin) (sq_nonneg (n 2))]
  have s1 : 1-n 2^2≤1 := by linarith only [sq_nonneg (n 2)]
  have H : 0≤h := kn_actual_whole_sphere_future_causal_reads_same_principal_half_cone
    P ε r e R n s1 v future causal
  have J0 : 0≤J := kn_actual_whole_sphere_real_angular_square_nonnegative A P.spin n v N S
  have G : -(δ/σ*h^2)+ε*(h*v.1.2+h*v.1.2)+J≤0 := by
    change -δ/σ*h*h+ε*(h*v.1.2+h*v.1.2)+J≤0 at causal
    simpa only [neg_div,neg_mul,mul_assoc,pow_two] using causal
  change ε*v.1.2≤δ/(2*σ)*h
  by_cases Z:h=0
  · have K := kn_actual_whole_sphere_collar_angular_clock_square A P.spin n v S.ne'
    change J+2*v.1.1*h=(2*A-P.spin^2*(1-n 2^2))/σ*h^2+σ*Q at K
    rw [Z] at G K
    have Jle : J≤0 := by simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul,
      neg_zero,add_zero,zero_add] using G
    have Q0 : Q=0 := by
      have E : J=σ*Q := by simpa only [mul_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add,add_zero] using K
      exact (mul_eq_zero.mp (E.symm.trans (le_antisymm Jle J0))).resolve_left S.ne'
    have v0 : v.2 0=0 := by unfold Q at Q0;nlinarith only [Q0,sq_nonneg (v.2 1),sq_nonneg (v.2 2)]
    have v1 : v.2 1=0 := by unfold Q at Q0;nlinarith only [Q0,sq_nonneg (v.2 0),sq_nonneg (v.2 2)]
    have w0 : v.1.1=0 := by
      simpa only [h,wholeSphereKNeta,smoothAzimuthSphereForm,v0,v1,mul_zero,sub_zero] using Z
    rw [Z,mul_zero]
    linarith only [future,w0]
  · have hp : 0<h := lt_of_le_of_ne H (Ne.symm Z)
    have E : ε*(h*v.1.2+h*v.1.2)≤δ/σ*h^2 := by linarith only [G,J0]
    have L : (2*h)*(ε*v.1.2)≤(2*h)*(δ/(2*σ)*h) := by
      convert E using 1
      · ring
      · field_simp [S.ne']
    exact le_of_mul_le_mul_left L (mul_pos (by norm_num) hp)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_whole_sphere_real_angular_square_nonnegative
#print axioms EMClassification.KNConverse.kn_actual_whole_sphere_future_causal_radial_barrier
