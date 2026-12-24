import TOD2_FORWARD_KN_ACTUAL_PUBLIC_KILLING_NORM_FORCES_UNBOUNDED_REAL_BOYER_LINDQUIST_RADIUS_M16

/-! The exact positive stationary monopole of the same KN metric
bounds its signed lapse gap from below at every radius. This is what
compares an arbitrary original ADM harmonic radius to the BL radius,
even before any limiting orthogonal marking is chosen. -/
namespace EMClassification.KNParameters
open Set Function Filter Topology
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem kn_actual_positive_stationary_mass_is_a_uniform_reciprocal_BL_radial_lower_bound
    (p:KNParameters) (z:p.Point) :
    p.mass/(2*z.2.1.val)≤p.metric z ((1:ℝ),0,0) ((1:ℝ),0,0)+1 := by
  let r:=z.2.1.val
  let n:=z.2.2.val
  let σ:=p.sigma r n
  have mr:p.mass<r:=(le_add_of_nonneg_right (Real.sqrt_nonneg _):p.mass≤p.outerRadius).trans_lt z.2.1.property
  have r0:0<r:=p.mass_pos.trans mr
  have nm:(∑i:Ix3,(n i)^2)=1:=by simpa only [spatialDot,pow_two] using z.2.2.property
  have nz:(n 2)^2≤1:=nm ▸ Finset.single_le_sum (f:=fun i:Ix3=>(n i)^2) (fun i _=>sq_nonneg _) (Finset.mem_univ 2)
  have σ₀:0<σ:=add_pos_of_pos_of_nonneg (sq_pos_of_pos r0) (mul_nonneg (sq_nonneg p.spin) (sq_nonneg (n 2)))
  have q:p.qsq≤p.mass^2:=by unfold qsq;linarith only [p.discriminant_nonneg,sq_nonneg p.spin]
  have a:p.spin^2≤p.mass^2:=by linarith only [p.discriminant_nonneg,sq_nonneg p.electric,sq_nonneg p.magnetic]
  have rr:p.mass^2≤r^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr mr.le) (add_nonneg r0.le p.mass_pos.le)]
  have s:σ≤2*r^2:=by
    have n' := mul_le_mul_of_nonneg_left nz (sq_nonneg p.spin)
    dsimp [σ,sigma];linarith only [n',a,rr]
  have u:p.mass*r≤2*p.mass*r-p.qsq:=by
    nlinarith only [q,mul_nonneg p.mass_pos.le (sub_nonneg.mpr mr.le)]
  have eq:p.metric z ((1:ℝ),0,0) ((1:ℝ),0,0)+1=(2*p.mass*r-p.qsq)/σ:=by
    calc _ = (p.spin^2*(1-(n 2)^2)-p.delta r)/σ+1 :=by simp [metric,axisForm,spatialDot,r,n,σ]
         _ = _ :=by field_simp [σ₀.ne'];dsimp [σ,sigma,delta];ring
  rw [eq]
  calc p.mass/(2*r)=(p.mass*r)/(2*r^2) :=by field_simp [r0.ne']
       _ ≤ (p.mass*r)/σ :=div_le_div_of_nonneg_left (mul_nonneg p.mass_pos.le r0.le) σ₀ s
       _ ≤ _ :=div_le_div_of_nonneg_right u σ₀.le

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_positive_stationary_mass_is_a_uniform_reciprocal_BL_radial_lower_bound
