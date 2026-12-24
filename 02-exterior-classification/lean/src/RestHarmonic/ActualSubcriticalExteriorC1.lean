import integration_tod3.RestActualExteriorJetCutBridge

namespace EMClassification.Tod3.RestNewton
open Set Filter Metric MeasureTheory Tod4
open scoped Topology ContDiff ENNReal
noncomputable section
set_option autoImplicit false

theorem rest_actual_half_radius_rpow_negative (r p : ℝ) (r0 : 0<r) :
    (r/2)^(-p)=(2:ℝ)^p*r^(-p) := by
  rw [Real.div_rpow r0.le (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),
    div_inv_eq_mul,mul_comm]

theorem rest_actual_subcritical_gradient_price_power
    (p C s : ℝ) (_p0 : 0<p) (p1 : p<1) (C0 : 0≤C) (s1 : 1≤s) :
    restGradientSubcriticalPrice p C s≤
      C*((volume : Measure SpaceModel).real (closedBall 0 1)+4*Real.pi/(1-p)+
        4*Real.pi+64*Real.pi/(1+p))*s^(-1-p) := by
  let V := (volume : Measure SpaceModel).real (closedBall 0 1)
  have V0 : 0≤V := ENNReal.toReal_nonneg
  have s0 : 0<s := zero_lt_one.trans_le s1
  have re : s^(-2:ℝ)≤s^(-1-p) :=
    Real.rpow_le_rpow_of_exponent_le s1 (by linarith only [p1])
  have r1 : s^(-2:ℝ)*s^(1-p)=s^(-1-p) := by
    rw [←Real.rpow_add s0,show (-2:ℝ)+(1-p)= -1-p by ring]
  have r2 : s^(-2-p)*s=s^(-1-p) := by
    calc
      _=s^(-2-p)*s^(1:ℝ) := by rw [Real.rpow_one]
      _=_ := by rw [←Real.rpow_add s0,show (-2:ℝ)-p+1= -1-p by ring]
  change C*s^(-2:ℝ)*(V+4*Real.pi*s^(1-p)/(1-p))+
    C*s^(-2-p)*(4*Real.pi*s)+(16*C)*(4*Real.pi*s^(-1-p)/(1+p))≤_
  calc
    _=(C*V)*s^(-2:ℝ)+(C*(4*Real.pi/(1-p)))*(s^(-2:ℝ)*s^(1-p))+
        (C*(4*Real.pi))*(s^(-2-p)*s)+(C*(64*Real.pi/(1+p)))*s^(-1-p) := by ring
    _≤_ := by
      rw [r1,r2]
      have H := mul_le_mul_of_nonneg_left re (mul_nonneg C0 V0)
      change _≤C*(V+4*Real.pi/(1-p)+4*Real.pi+64*Real.pi/(1+p))*s^(-1-p)
      linarith only [H]

theorem rest_actual_subcritical_Newton_returns_exterior_C1
    (W : SpaceModel→ℝ) (b C p A : ℝ) (init : actualRestInitialJets W b C)
    (p0 : 0<p) (p1 : p<1) (A0 : 0≤A)
    (Hs : ∀y,|graphCoreLaplacian W y|≤A*actualRestShortSourceDecay p y) :
    RestActualExteriorFirstJetRate W p := by
  let V := (volume : Measure SpaceModel).real (closedBall 0 1)
  let C₀ := graphNewtonScale*A*(V+4*Real.pi/(1-p)+2*Real.pi+16*Real.pi/p)*(2:ℝ)^p
  let C₁ := graphNewtonScale*A*(V+4*Real.pi/(1-p)+4*Real.pi+64*Real.pi/(1+p))*(2:ℝ)^(p+1)
  have V0 : 0≤V := ENNReal.toReal_nonneg
  have k0 : 0≤graphNewtonScale := by unfold graphNewtonScale; positivity
  have C₀0 : 0≤C₀ := by unfold C₀; positivity
  have C₁0 : 0≤C₁ := by unfold C₁; positivity
  refine ⟨2,C₀+C₁,add_nonneg C₀0 C₁0,?_,?_⟩
  · intro x h
    have h0 : 0<‖x‖ := by linarith only [h]
    have h1 : 1≤‖x‖/2 := by linarith only [h]
    have P := actual_rest_same_field_subcritical_gain W b C p A init p0 p1 A0 Hs x h.le
    refine P.trans ((mul_le_mul_of_nonneg_left (actual_rest_subcritical_price_power p A _ p0 p1 A0 h1) k0).trans ?_)
    rw [rest_actual_half_radius_rpow_negative _ p h0]
    change graphNewtonScale*(A*(V+4*Real.pi/(1-p)+2*Real.pi+16*Real.pi/p)*((2:ℝ)^p*‖x‖^(-p)))≤_
    unfold C₀
    have N := mul_nonneg C₁0 (Real.rpow_nonneg h0.le (-p))
    linarith only [N]
  · intro x h i
    have h0 : 0<‖x‖ := by linarith only [h]
    have h1 : 1≤‖x‖/2 := by linarith only [h]
    have P := actual_rest_same_field_subcritical_gradient_gain W b C p A init p0 p1 A0 Hs x h.le i
    refine P.trans ((mul_le_mul_of_nonneg_left (rest_actual_subcritical_gradient_price_power p A _ p0 p1 A0 h1) k0).trans ?_)
    rw [show -1-p= -(p+1) by ring,rest_actual_half_radius_rpow_negative _ (p+1) h0]
    rw [show -p-1= -(p+1) by ring]
    change graphNewtonScale*(A*(V+4*Real.pi/(1-p)+4*Real.pi+64*Real.pi/(1+p))*
      ((2:ℝ)^(p+1)*‖x‖^(-(p+1))))≤_
    unfold C₁
    have N := mul_nonneg C₀0 (Real.rpow_nonneg h0.le (-(p+1)))
    linarith only [N]

#print axioms rest_actual_subcritical_gradient_price_power
#print axioms rest_actual_subcritical_Newton_returns_exterior_C1
end
end EMClassification.Tod3.RestNewton