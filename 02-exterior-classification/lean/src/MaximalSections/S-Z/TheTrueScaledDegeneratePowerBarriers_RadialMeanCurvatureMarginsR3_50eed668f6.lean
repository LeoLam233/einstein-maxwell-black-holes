import TOD4_GRAPH_MODEL_BARRIER_FLUX_R3
import Mathlib.Tactic

namespace EMClassification.Tod4
open Set Filter
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def c30rTod5DegenerateScaledPowerSlope (L p a r : ℝ) : ℝ :=
  (-(L*p)*a)*r^(-p-1)

def c30rTod5DegenerateRadialDensityFlux (Γ d L p a r : ℝ) : ℝ :=
  let s := c30rTod5DegenerateScaledPowerSlope L p a r
  d*Real.sqrt Γ*r^3*s/Real.sqrt (1-r^4*s^2)

/-- The derivative is of the actual time-scaled barrier, not of an
independent function with a postulated slope. The additive reference height
has zero derivative, including when its value is chosen by the old rim. -/
theorem c30rTod5_the_native_degenerate_power_slope_is_the_derivative_of_its_actual_rescaled_graph
    (e r B L r₀ p : ℝ) (E : 0<e) (R : 0<r) :
    HasDerivAt (fun y : ℝ => e*(B+L*((e*y)^(-p)-r₀^(-p))))
      (c30rTod5DegenerateScaledPowerSlope L p (e^(1-p)) r) r := by
  have D := Real.hasDerivAt_rpow_const (p:=-p) (x:=e*r) (Or.inl (mul_pos E R).ne')
  have v := ((D.sub (hasDerivAt_const (e*r) (r₀^(-p)))).const_mul L).const_add B
  have H := (v.comp r ((hasDerivAt_id r).const_mul e)).const_mul e
  have eread : e^(-p-1)*e^2=e^(1-p) := by
    rw [← Real.rpow_natCast e 2, ← Real.rpow_add E]
    congr 1
    push_cast
    ring
  convert H using 1
  · rfl
  · unfold c30rTod5DegenerateScaledPowerSlope
    rw [Real.mul_rpow E.le R.le,←eread]
    ring

private theorem c30rTod5DegeneratePowerPressureRows (L p a r : ℝ) (R : 0<r) :
    r^4*(c30rTod5DegenerateScaledPowerSlope L p a r)^2=(L*p*a)^2*r^(2-2*p) ∧
    r^3*c30rTod5DegenerateScaledPowerSlope L p a r= -(L*p*a)*r^(2-p) := by
  have e₁ : r^4*(r^(-p-1))^2=r^(2-2*p) := by
    rw [← Real.rpow_natCast r 4, ← Real.rpow_natCast (r^(-p-1)) 2, ←Real.rpow_mul R.le,
      ←Real.rpow_add R]
    congr 1
    push_cast
    ring
  have e₂ : r^3*r^(-p-1)=r^(2-p) := by
    rw [← Real.rpow_natCast r 3,←Real.rpow_add R]
    congr 1
    push_cast
    ring
  constructor
  · unfold c30rTod5DegenerateScaledPowerSlope
    calc
      _=(L*p*a)^2*(r^4*(r^(-p-1))^2) := by ring
      _=_ := by rw [e₁]
  · unfold c30rTod5DegenerateScaledPowerSlope
    calc
      _= -(L*p*a)*(r^3*r^(-p-1)) := by ring
      _=_ := by rw [e₂]

/-- On the genuine fixed ratio band both directions of the one radial
power graph have a uniform strict pressure, and the *same* positive
volume density \(\Gamma d\) gives their opposing mean curvature margins.
The two actual angular divergences are zero by the preceding model flux
identity; no condition on the size or sign of either angular shift is used. -/
theorem c30rTod5_the_actual_degenerate_model_on_its_whole_fixed_ratio_band_has_two_strict_radial_mean_margins
    (Γ Γmax d L p a r : ℝ) (G : 0<Γ) (Gm : Γ≤Γmax) (d₀ : 0<d)
    (L₀ : 0<L) (p₀ : 0<p) (p₁ : p<1) (a₀ : 0≤a)
    (small : a≤1/(4*(L*p+1))) (rr : r∈Icc (1/2:ℝ) 2) :
    let c := L*p*(2-p)/(2*Real.sqrt Γmax)
    0<c ∧
    (3/4:ℝ)≤1-r^4*(c30rTod5DegenerateScaledPowerSlope L p a r)^2 ∧
    (3/4:ℝ)≤1-r^4*(c30rTod5DegenerateScaledPowerSlope L p (-a) r)^2 ∧
    deriv (c30rTod5DegenerateRadialDensityFlux Γ d L p a) r/(Γ*d)≤ -c*a ∧
    c*a≤deriv (c30rTod5DegenerateRadialDensityFlux Γ d L p (-a)) r/(Γ*d) := by
  intro c
  have R : 0<r := (by norm_num : (0:ℝ)<1/2).trans_le rr.1
  have w0 : 0<1-p := sub_pos.mpr p₁
  have w1 : 1-p≤1 := by linarith only [p₀]
  have wlow : (1/2:ℝ)≤r^(1-p) := by
    calc
      (1/2:ℝ)=(1/2:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _≤(1/2:ℝ)^(1-p) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) w1
      _≤_ := Real.rpow_le_rpow (by norm_num) rr.1 w0.le
  have whigh : r^(1-p)≤2 := by
    calc
      _≤(2:ℝ)^(1-p) := Real.rpow_le_rpow R.le rr.2 w0.le
      _≤(2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) w1
      _=2 := Real.rpow_one _
  have A : 0≤L*p*a := by positivity
  have hsmall := (le_div_iff₀ (by positivity : 0<4*(L*p+1))).mp small
  have k : L*p*a≤1/4 := by nlinarith only [hsmall,a₀]
  have T : L*p*a*r^(1-p)≤1/2 := by
    have J := mul_le_mul k whigh (Real.rpow_nonneg R.le _) (by norm_num : (0:ℝ)≤1/4)
    simpa only [show (1/4:ℝ)*2=1/2 by norm_num] using J
  have Z0 : 0≤L*p*a*r^(1-p) := by positivity
  have Z : (L*p*a*r^(1-p))^2≤(1/2:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr T) (show 0≤1/2+L*p*a*r^(1-p) by linarith only [Z0])]
  have pw : r^(2-2*p)=(r^(1-p))^2 := by
    rw [←Real.rpow_natCast (r^(1-p)) 2,←Real.rpow_mul R.le]
    congr 1
    push_cast
    ring
  have RQ : (3/4:ℝ)≤1-(L*p*a)^2*r^(2-2*p) := by
    rw [pw]
    nlinarith only [Z]
  have out : (3/4:ℝ)≤1-r^4*(c30rTod5DegenerateScaledPowerSlope L p a r)^2 := by
    rwa [(c30rTod5DegeneratePowerPressureRows L p a r R).1]
  have sNeg (z : ℝ) : c30rTod5DegenerateScaledPowerSlope L p (-a) z =
      -c30rTod5DegenerateScaledPowerSlope L p a z := by
    unfold c30rTod5DegenerateScaledPowerSlope
    ring
  have read : c30rTod5DegenerateRadialDensityFlux Γ d L p a =ᶠ[𝓝 r]
      graphBarrierModelFlux (d*Real.sqrt Γ*L*p*a) ((L*p*a)^2) (2-p) (2-2*p) := by
    filter_upwards [lt_mem_nhds R] with z Z
    have pr := c30rTod5DegeneratePowerPressureRows L p a z Z
    have hnum : d*Real.sqrt Γ*z^3*c30rTod5DegenerateScaledPowerSlope L p a z =
        (-(d*Real.sqrt Γ*L*p*a))*z^(2-p) := by
      calc
        _=(d*Real.sqrt Γ)*(z^3*c30rTod5DegenerateScaledPowerSlope L p a z) := by ring
        _=_ := by rw [pr.2]; ring
    change _/Real.sqrt (1-z^4*(c30rTod5DegenerateScaledPowerSlope L p a z)^2)=
      _/Real.sqrt (1-(L*p*a)^2*z^(2-2*p))
    rw [pr.1]
    exact congrArg (fun v : ℝ=>v/Real.sqrt (1-(L*p*a)^2*z^(2-2*p))) hnum
  have sign : deriv (c30rTod5DegenerateRadialDensityFlux Γ d L p a) r ≤
        -(d*Real.sqrt Γ*L*p*a)*(2-p)*r^(1-p) := by
    rw [read.deriv_eq]
    have h := graphBarrierModelFlux_negative_bound (d*Real.sqrt Γ*L*p*a) ((L*p*a)^2) (2-p) (2-2*p) r
      (by positivity) (sq_nonneg _) (by linarith only [p₁]) (by linarith only [p₁]) R
      ((by norm_num : (0:ℝ)<3/4).trans_le RQ)
    rwa [show 2-p-1=1-p by ring] at h
  have B : 0<Γ*d := mul_pos G d₀
  have Γ₀ : 0<Γmax := G.trans_le Gm
  have P2 : 0<2-p := by linarith only [p₁]
  have C0 : 0<c := by dsimp only [c]; positivity
  have A0 : 0≤L*p*(2-p)*a := by positivity
  have q : 1/(2*Real.sqrt Γmax)≤r^(1-p)/Real.sqrt Γ := by
    have qa : 0<Real.sqrt Γ := Real.sqrt_pos.2 G
    calc
      _=(1/2:ℝ)/Real.sqrt Γmax := by ring
      _≤(1/2:ℝ)/Real.sqrt Γ :=
        div_le_div_of_nonneg_left (by norm_num) qa (Real.sqrt_le_sqrt Gm)
      _≤_ := div_le_div_of_nonneg_right wlow qa.le
  have comp : deriv (c30rTod5DegenerateRadialDensityFlux Γ d L p a) r/(Γ*d)≤ -c*a := by
    refine (div_le_div_of_nonneg_right sign B.le).trans ?_
    have F : (-(d*Real.sqrt Γ*L*p*a)*(2-p)*r^(1-p))/(Γ*d)=
        -(L*p*(2-p)*a)*(r^(1-p)/Real.sqrt Γ) := by
      have hG : Real.sqrt Γ*Real.sqrt Γ=Γ := Real.mul_self_sqrt G.le
      have Fs : Real.sqrt Γ≠0 := (Real.sqrt_pos.2 G).ne'
      have frac : d*Real.sqrt Γ/(Γ*d)=1/Real.sqrt Γ := by
        apply (div_eq_div_iff B.ne' Fs).2
        rw [mul_assoc,hG,one_mul,mul_comm d Γ]
      calc
        _= -(L*p*(2-p)*a)*r^(1-p)*(d*Real.sqrt Γ/(Γ*d)) := by ring
        _=_ := by rw [frac]; ring
    rw [F]
    calc
      _≤ -(L*p*(2-p)*a)*(1/(2*Real.sqrt Γmax)) := mul_le_mul_of_nonpos_left q (neg_nonpos.mpr A0)
      _=_ := by dsimp only [c]; ring
  refine ⟨C0,out,by rw [sNeg,neg_sq]; exact out,comp,?_⟩
  have flip : c30rTod5DegenerateRadialDensityFlux Γ d L p (-a)=
      fun z=> -c30rTod5DegenerateRadialDensityFlux Γ d L p a z := by
    funext z
    unfold c30rTod5DegenerateRadialDensityFlux
    dsimp only
    rw [sNeg,neg_sq,mul_neg,neg_div]
  rw [flip]
  change c*a≤deriv (-c30rTod5DegenerateRadialDensityFlux Γ d L p a) r/(Γ*d)
  rw [deriv.neg,neg_div]
  simpa only [neg_mul,neg_neg] using neg_le_neg comp

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_native_degenerate_power_slope_is_the_derivative_of_its_actual_rescaled_graph
#print axioms EMClassification.Tod4.c30rTod5_the_actual_degenerate_model_on_its_whole_fixed_ratio_band_has_two_strict_radial_mean_margins