import C30RTod5TheTrueScaledDegeneratePowerBarriersPayBothOriginalRadialMeanCurvatureMarginsR3

namespace EMClassification.Tod4
open Set Filter
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def c30rTod5ActualNondegenerateScaledPowerSlope (k p a r:ℝ):ℝ :=
  -(k*p*a)*r^(p-1)

def c30rTod5ActualNondegenerateRadialDensityFlux (Γ q κ k p a r:ℝ):ℝ :=
  let u:=c30rTod5ActualNondegenerateScaledPowerSlope k p a r
  q*Real.sqrt Γ*κ^2*r^2*u/Real.sqrt (1-κ^2*r^2*u^2)

/-- The actual Rindler barrier has this derivative in the genuine
fixed ratio radius, with the original height left in its own time. -/
theorem c30rTod5_the_actual_rindler_power_height_has_its_own_native_scaled_radial_derivative
    (ε r B k r₀ p:ℝ)(ep:0<ε)(rp:0<r):
    HasDerivAt (fun u:ℝ=>B+k*(r₀^p-(ε*u)^p))
      (c30rTod5ActualNondegenerateScaledPowerSlope k p (ε^p) r) r:=by
  have h:=Real.hasDerivAt_rpow_const (p:=p) (x:=ε*r) (Or.inl (mul_pos ep rp).ne')
  have d:=(((hasDerivAt_const (ε*r) (r₀^p)).sub h).const_mul k).const_add B
  have e:=d.comp r ((hasDerivAt_id r).const_mul ε)
  convert e using 1
  · rfl
  · have eq:ε^(p-1)*ε=ε^p:=by
      calc
        ε^(p-1)*ε=ε^(p-1)*ε^(1:ℝ):=by rw [Real.rpow_one]
        _=ε^p:=by rw [←Real.rpow_add ep,sub_add_cancel]
    unfold c30rTod5ActualNondegenerateScaledPowerSlope
    rw [Real.mul_rpow ep.le rp.le,←eq]
    ring

private theorem c30rTod5_the_rindler_power_graph_reads_its_own_shift_free_radial_square
    (κ k p a r:ℝ)(rp:0<r):
    κ^2*r^2*(c30rTod5ActualNondegenerateScaledPowerSlope k p a r)^2=(κ*k*p*a)^2*r^(2*p) ∧
    r^2*c30rTod5ActualNondegenerateScaledPowerSlope k p a r= -(k*p*a)*r^(p+1):=by
  have f:r^2*(r^(p-1))^2=r^(2*p):=by
    rw [←Real.rpow_natCast r 2,←Real.rpow_natCast (r^(p-1)) 2,←Real.rpow_mul rp.le,
      ←Real.rpow_add rp]
    congr 1
    push_cast
    ring
  have h:r^2*r^(p-1)=r^(p+1):=by
    rw [←Real.rpow_natCast r 2,←Real.rpow_add rp]
    congr 1
    push_cast
    ring
  constructor
  · unfold c30rTod5ActualNondegenerateScaledPowerSlope
    calc
      _=(κ*k*p*a)^2*(r^2*(r^(p-1))^2):=by ring
      _=_:=by rw [f]
  · unfold c30rTod5ActualNondegenerateScaledPowerSlope
    calc
      _= -(k*p*a)*(r^2*r^(p-1)):=by ring
      _=_:=by rw [h]

/-- Before any metric perturbation the physical nondegenerate
mean-curvature comparison has opposite, quantitative signs. On
a fixed angular/radial room the same signed radial graph retains
uniform strict pressure. The constants depend on the actual
normal model, without any angle or height of a comparison solution. -/
theorem c30rTod5_the_same_actual_nondegenerate_model_has_opposite_uniform_strict_power_barrier_margins
    (Γ Γmax d κ k p a r:ℝ)(G:0<Γ)(GG:Γ≤Γmax)(dP:0<d)(κp:0<κ)
    (kp:0<k)(pp:0<p)(pl:p<1)(a0:0≤a)
    (small:a≤1/(4*(κ*k*p+1)))(rI:r∈Icc (1/2:ℝ) 2):
    let c:=κ*k*p*(p+1)/(4*Real.sqrt Γmax)
    0<c ∧
    (3/4:ℝ)≤1-κ^2*r^2*(c30rTod5ActualNondegenerateScaledPowerSlope k p a r)^2 ∧
    (3/4:ℝ)≤1-κ^2*r^2*(c30rTod5ActualNondegenerateScaledPowerSlope k p (-a) r)^2 ∧
    deriv (c30rTod5ActualNondegenerateRadialDensityFlux Γ d κ k p a) r/(Γ*κ*r*d)≤ -c*a ∧
    c*a≤deriv (c30rTod5ActualNondegenerateRadialDensityFlux Γ d κ k p (-a)) r/(Γ*κ*r*d):=by
  intro c
  have R:0<r:=(by norm_num:(0:ℝ)<1/2).trans_le rI.1
  have high:r^p≤2:=calc
    _≤(2:ℝ)^p:=Real.rpow_le_rpow R.le rI.2 pp.le
    _≤(2:ℝ)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) pl.le
    _=2:=Real.rpow_one _
  have low:(1/2:ℝ)≤r^p:=calc
    (1/2:ℝ)=(1/2:ℝ)^(1:ℝ):=(Real.rpow_one _).symm
    _≤(1/2:ℝ)^p:=Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) pl.le
    _≤_:=Real.rpow_le_rpow (by norm_num) rI.1 pp.le
  have sa:κ*k*p*a≤1/4:=by
    have j:=(le_div_iff₀ (by positivity:0<4*(κ*k*p+1))).mp small
    nlinarith only [j,a0]
  have sp:0≤κ*k*p*a*r^p:=by positivity
  have sp1:κ*k*p*a*r^p≤1/2:=by
    simpa only [show (1/4:ℝ)*2=1/2 by norm_num] using
      mul_le_mul sa high (Real.rpow_nonneg R.le _) (by norm_num:(0:ℝ)≤1/4)
  have sp2:(κ*k*p*a*r^p)^2≤(1/2:ℝ)^2:=by
    nlinarith only [mul_nonneg (sub_nonneg.mpr sp1) (show 0≤1/2+κ*k*p*a*r^p by linarith only [sp])]
  have exp:r^(2*p)=(r^p)^2:=by rw [←Real.rpow_natCast (r^p) 2,←Real.rpow_mul R.le];norm_num [mul_comm]
  have P:(3/4:ℝ)≤1-(κ*k*p*a)^2*r^(2*p):=by rw [exp];nlinarith only [sp2]
  have PU:(3/4:ℝ)≤1-κ^2*r^2*(c30rTod5ActualNondegenerateScaledPowerSlope k p a r)^2:=by
    rwa [(c30rTod5_the_rindler_power_graph_reads_its_own_shift_free_radial_square κ k p a r R).1]
  have eq:c30rTod5ActualNondegenerateRadialDensityFlux Γ d κ k p a =ᶠ[𝓝 r]
      graphBarrierModelFlux (d*Real.sqrt Γ*κ^2*k*p*a) ((κ*k*p*a)^2) (p+1) (2*p):=by
    filter_upwards [lt_mem_nhds R] with z Z
    obtain ⟨p₁,p₂⟩:=c30rTod5_the_rindler_power_graph_reads_its_own_shift_free_radial_square κ k p a z Z
    have f:d*Real.sqrt Γ*κ^2*z^2*c30rTod5ActualNondegenerateScaledPowerSlope k p a z=
        -(d*Real.sqrt Γ*κ^2*k*p*a)*z^(p+1):=by
      calc
        _=d*Real.sqrt Γ*κ^2*(z^2*c30rTod5ActualNondegenerateScaledPowerSlope k p a z):=by ring
        _=_:=by rw [p₂];ring
    unfold c30rTod5ActualNondegenerateRadialDensityFlux graphBarrierModelFlux
    dsimp only
    rw [f,p₁]
  have F:deriv (c30rTod5ActualNondegenerateRadialDensityFlux Γ d κ k p a) r≤
      -(d*Real.sqrt Γ*κ^2*k*p*a)*(p+1)*r^p:=by
    rw [eq.deriv_eq]
    have h:=graphBarrierModelFlux_negative_bound (d*Real.sqrt Γ*κ^2*k*p*a) ((κ*k*p*a)^2)
      (p+1) (2*p) r (by positivity) (sq_nonneg _) (by positivity) (by positivity) R
      ((by norm_num:(0:ℝ)<3/4).trans_le P)
    rwa [add_sub_cancel_right] at h
  have den:0<Γ*κ*r*d:=by positivity
  have rt:0<Real.sqrt Γ:=Real.sqrt_pos.2 G
  have GGp:0<Γmax:=G.trans_le GG
  have ratio:(1/4:ℝ)≤r^p/r:=(le_div_iff₀ R).mpr (by nlinarith only [rI.2,low])
  have ratio2:1/(4*Real.sqrt Γmax)≤(r^p/r)/Real.sqrt Γ:=calc
    _=(1/4:ℝ)/Real.sqrt Γmax:=by ring
    _≤(1/4:ℝ)/Real.sqrt Γ:=div_le_div_of_nonneg_left (by norm_num) rt (Real.sqrt_le_sqrt GG)
    _≤_:=div_le_div_of_nonneg_right ratio rt.le
  have out:deriv (c30rTod5ActualNondegenerateRadialDensityFlux Γ d κ k p a) r/(Γ*κ*r*d)≤ -c*a:=by
    refine (div_le_div_of_nonneg_right F den.le).trans ?_
    have frac:(-(d*Real.sqrt Γ*κ^2*k*p*a)*(p+1)*r^p)/(Γ*κ*r*d)=
        -(κ*k*p*(p+1)*a)*((r^p/r)/Real.sqrt Γ):=by
      have Bn:Γ*κ*d≠0:=by positivity
      have w:d*Real.sqrt Γ*κ^2/(Γ*κ*d)=κ/Real.sqrt Γ:=by
        apply (div_eq_div_iff Bn rt.ne').2
        calc
          _=d*κ^2*(Real.sqrt Γ)^2:=by ring
          _=_:=by rw [Real.sq_sqrt G.le];ring
      calc
        _= -(k*p*(p+1)*a)*(r^p/r)*(d*Real.sqrt Γ*κ^2/(Γ*κ*d)):=by
          field_simp [G.ne',κp.ne',R.ne',dP.ne'] <;> ring
        _=_:=by rw [w] <;> ring
    rw [frac]
    calc
      _≤ -(κ*k*p*(p+1)*a)*(1/(4*Real.sqrt Γmax)):=
        mul_le_mul_of_nonpos_left ratio2 (neg_nonpos.mpr (by positivity))
      _=_:=by dsimp [c];ring
  have flipSlope (z:ℝ):c30rTod5ActualNondegenerateScaledPowerSlope k p (-a) z=
      -c30rTod5ActualNondegenerateScaledPowerSlope k p a z:=by unfold c30rTod5ActualNondegenerateScaledPowerSlope;ring
  have flip:c30rTod5ActualNondegenerateRadialDensityFlux Γ d κ k p (-a)=
      fun z=> -c30rTod5ActualNondegenerateRadialDensityFlux Γ d κ k p a z:=by
    funext z
    unfold c30rTod5ActualNondegenerateRadialDensityFlux
    dsimp only
    rw [flipSlope,neg_sq,mul_neg,neg_div]
  refine ⟨by dsimp [c];positivity,PU,by rw [flipSlope,neg_sq];exact PU,out,?_⟩
  rw [flip]
  change c*a≤deriv (-c30rTod5ActualNondegenerateRadialDensityFlux Γ d κ k p a) r/(Γ*κ*r*d)
  rw [deriv.neg,neg_div]
  simpa only [neg_mul,neg_neg] using neg_le_neg out

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_rindler_power_height_has_its_own_native_scaled_radial_derivative
#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_nondegenerate_model_has_opposite_uniform_strict_power_barrier_margins
