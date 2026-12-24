import integration_tod3.RestNewtonActualRestOrderMonopoles

/-! Extracting the actual rates and not only an unevaluated integral.
The first subcritical rate improves the decay exponent, the
supercritical intermediate rate reads the total source, and the
last true gradient gives the original logarithmic error. -/
namespace EMClassification.Tod3.RestNewton
open Set Filter MeasureTheory Metric Tod4
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false

theorem actual_rest_subcritical_price_power (p C s : ℝ)
    (_p0 : 0<p) (p1 : p<1) (C0 : 0≤C) (s1 : 1≤s) :
    actualRestNewtonSubcriticalPrice p C s≤
      C*((volume : Measure SpaceModel).real (closedBall 0 1)+
        4*Real.pi/(1-p)+2*Real.pi+16*Real.pi/p)*s^(-p) := by
  let V := (volume : Measure SpaceModel).real (closedBall 0 1)
  have V0 : 0≤V := ENNReal.toReal_nonneg
  have s0 : 0<s := zero_lt_one.trans_le s1
  have re : s⁻¹≤s^(-p) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le s1 (by linarith only [p1])
  have r1 : s⁻¹*s^(1-p)=s^(-p) := by
    rw [←Real.rpow_neg_one,←Real.rpow_add s0,show (-1:ℝ)+(1-p)= -p by ring]
  have r2 : s^(-2-p)*s^2=s^(-p) := by
    rw [←Real.rpow_natCast,←Real.rpow_add s0,show (-2:ℝ)-p+(↑(2:ℕ):ℝ)= -p by push_cast; ring]
  change C/s*(V+4*Real.pi*s^(1-p)/(1-p))+
    C*s^(-2-p)*(4*Real.pi*(s^2/2))+(4*C)*(4*Real.pi*s^(-p)/p)≤_
  calc
    _=(C*V)*s⁻¹+(C*(4*Real.pi/(1-p)))*(s⁻¹*s^(1-p))+
        (C*(2*Real.pi))*(s^(-2-p)*s^2)+(C*(16*Real.pi/p))*s^(-p) := by ring
    _≤_ := by
      rw [r1,r2]
      have H := mul_le_mul_of_nonneg_left re (mul_nonneg C0 V0)
      change _≤C*(V+4*Real.pi/(1-p)+2*Real.pi+16*Real.pi/p)*s^(-p)
      linarith only [H]

theorem actual_rest_supercritical_price_power
    (q t A B C r : ℝ) (q0 : 0<q) (_q3 : q<3) (t3 : 3<t) (t4 : t<4)
    (A0 : 0≤A) (B0 : 0≤B) (C0 : 0≤C) (r2 : 2≤r) :
    let s := r/2
    let V := (volume : Measure SpaceModel).real (closedBall 0 1)
    actualRestWeightedCenteredPrice q t A B C r (V+4*Real.pi*s^(4-t)/(4-t))≤
      C*(B*(V+4*Real.pi/(4-t))+4*Real.pi*A/(3-q)+8*Real.pi*A/(t-3))*s^(3-q-t) := by
  let s := r/2
  let V := (volume : Measure SpaceModel).real (closedBall 0 1)
  let J := V+4*Real.pi*s^(4-t)/(4-t)
  have V0 : 0≤V := ENNReal.toReal_nonneg
  have r0 : 0<r := by linarith only [r2]
  have s0 : 0<s := half_pos r0
  have s1 : 1≤s := by dsimp [s]; linarith only [r2]
  have sr : s≤r := by dsimp [s]; linarith only [r0]
  have U := Real.rpow_le_rpow_of_nonpos s0 sr (by linarith only [q0] : -q-1≤0)
  have R := Real.rpow_le_rpow_of_nonpos s0 sr (neg_nonpos.mpr q0.le)
  have T : 1≤s^(4-t) := by
    have H := Real.rpow_le_rpow zero_le_one s1 (by linarith only [t4] : 0≤4-t)
    simpa only [Real.one_rpow] using H
  have JJ : J≤(V+4*Real.pi/(4-t))*s^(4-t) := by
    have H := mul_le_mul_of_nonneg_left T V0
    calc
      J=V*1+(4*Real.pi/(4-t))*s^(4-t) := by unfold J; ring
      _≤V*s^(4-t)+(4*Real.pi/(4-t))*s^(4-t) := add_le_add H (le_refl _)
      _=_ := by ring
  have j0 : 0≤J := by dsimp [J]; positivity
  have j1 : 0≤V+4*Real.pi/(4-t) := by positivity
  have p1 : (B*C*r^(-q-1))*J≤(B*C)*(V+4*Real.pi/(4-t))*s^(3-q-t) := calc
    _≤(B*C*s^(-q-1))*((V+4*Real.pi/(4-t))*s^(4-t)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left U (mul_nonneg B0 C0)) JJ j0 (by positivity)
    _=(B*C)*(V+4*Real.pi/(4-t))*(s^(-q-1)*s^(4-t)) := by ring
    _=_ := by rw [←Real.rpow_add s0,show (-q-1)+(4-t)=3-q-t by ring]
  have p2 : (A*C*s^(-t))*(4*Real.pi*(s^(3-q)/(3-q)))=
      (A*C*(4*Real.pi/(3-q)))*s^(3-q-t) := calc
    _=(A*C*(4*Real.pi/(3-q)))*(s^(-t)*s^(3-q)) := by ring
    _=_ := by rw [←Real.rpow_add s0,show (-t)+(3-q)=3-q-t by ring]
  have p3 : (A*(s^(-q)+r^(-q))*C)*(4*Real.pi*s^(3-t)/(t-3))≤
      (A*C*(8*Real.pi/(t-3)))*s^(3-q-t) := calc
    _≤(A*(s^(-q)+s^(-q))*C)*(4*Real.pi*s^(3-t)/(t-3)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) R) A0) C0) (by positivity)
    _=(A*C*(8*Real.pi/(t-3)))*(s^(-q)*s^(3-t)) := by ring
    _=_ := by rw [←Real.rpow_add s0,show (-q)+(3-t)=3-q-t by ring]
  change (B*C*r^(-q-1))*J+(A*C*s^(-t))*(4*Real.pi*(s^(3-q)/(3-q)))+
    (A*(s^(-q)+r^(-q))*C)*(4*Real.pi*s^(3-t)/(t-3))≤_
  calc
    _≤(B*C)*(V+4*Real.pi/(4-t))*s^(3-q-t)+(A*C*(4*Real.pi/(3-q)))*s^(3-q-t)+
        (A*C*(8*Real.pi/(t-3)))*s^(3-q-t) := add_le_add (add_le_add p1 p2.le) p3
    _=C*(B*(V+4*Real.pi/(4-t))+4*Real.pi*A/(3-q)+8*Real.pi*A/(t-3))*s^(3-q-t) := by ring

theorem actual_rest_critical_gradient_exact_price
    (C r : ℝ) (r2 : 2≤r) :
    actualRestWeightedCenteredPrice 2 4 graphNewtonScale (32*graphNewtonScale) C r
      ((volume : Measure SpaceModel).real (closedBall 0 1)+4*Real.pi*Real.log (r/2)) =
    graphNewtonScale*C*(32*(volume : Measure SpaceModel).real (closedBall 0 1)+
      72*Real.pi+128*Real.pi*Real.log (r/2))/r^3 := by
  let s := r/2
  have r0 : 0<r := by linarith only [r2]
  have hr : r≠0 := r0.ne'
  have hs : s≠0 := (half_pos r0).ne'
  have A (x : ℝ) (hx : 0≤x) (j : ℕ) : x^(-(j:ℝ))=(x^j)⁻¹ := by
    rw [Real.rpow_neg hx,Real.rpow_natCast]
  unfold actualRestWeightedCenteredPrice
  rw [show (-2-1:ℝ)= -3 by norm_num,show (3-2:ℝ)=1 by norm_num,
    show (3-4:ℝ)= -1 by norm_num,show (4-3:ℝ)=1 by norm_num,
    Real.rpow_neg_one,Real.rpow_one,div_one,
    show r^(-3:ℝ)=(r^3)⁻¹ from A r r0.le 3,
    show (r/2)^(-4:ℝ)=((r/2)^4)⁻¹ from A (r/2) (half_pos r0).le 4,
    show r^(-2:ℝ)=(r^2)⁻¹ from A r r0.le 2,
    show (r/2)^(-2:ℝ)=((r/2)^2)⁻¹ from A (r/2) (half_pos r0).le 2]
  generalize Real.log (r/2)=L
  field_simp [hr,hs]
  ring

#print axioms actual_rest_subcritical_price_power
#print axioms actual_rest_supercritical_price_power
#print axioms actual_rest_critical_gradient_exact_price
end
end EMClassification.Tod3.RestNewton
