import TOD2_NORM_ACTUAL_D_ENERGY_FROM_MEASURED_ROWS_R3
import TOD2_NORM_ACTUAL_MIXED_REMAINDER_L2_R5
import TOD2_NORM_TRUE_PLANE_P_SHADOW_BUDGET_R2

/-! The complete D-side norm budget. The preexisting signed
whole-plane identity now directly receives the physically
sized mixed remainder and the three true P shadows. Its
constant is chosen once from the original coefficient bound. -/
namespace EMClassification
open Set Filter Function Matrix MeasureTheory
open scoped ContDiff Topology Matrix BigOperators
noncomputable section
set_option maxRecDepth 4650
set_option maxHeartbeats 4400000

theorem norm_same_plane_D_final_budget_constant
    (K:ℝ) (k:1≤K) :
    ∃C≥1,∀(ε m a U G P Rem:ℝ),(0≤ε)→(0≤m)→(0≤a)→(0≤U)→(0≤P)→
      let C₀ := 12*K^2+8*K+1
      m≤Real.sqrt (C₀+3*C₀^2)*G+Real.sqrt 12*Rem→
      G≤K*P→
      Rem≤Real.sqrt 6*(K*ε*U+12*K^2*ε^2*(m+2*a+4*K*P))→
      m≤C*(P+ε*U+ε^2*(m+a+P)) := by
  let C₀ := 12*K^2+8*K+1
  let a₀ := Real.sqrt (C₀+3*C₀^2)*K
  let a₁ := Real.sqrt 12*Real.sqrt 6*K
  let a₂ := (Real.sqrt 12*Real.sqrt 6*12*K^2)*(4*K+2)
  let C := 1+a₀+a₁+a₂
  have k0 : 0≤K := zero_le_one.trans k
  have b₀ : 0≤a₀ := by unfold a₀;positivity
  have b₁ : 0≤a₁ := by unfold a₁;positivity
  have b₂ : 0≤a₂ := by unfold a₂;positivity
  have B : 1≤C := by unfold C;linarith only [b₀,b₁,b₂]
  refine ⟨C,B,?_⟩
  intro ε m a U G P Rem e0 m0 a0 U0 P0 _actualC₀ M g R
  have bT : m+2*a+4*K*P≤(4*K+2)*(m+a+P) := by
    nlinarith only [mul_nonneg k0 m0,mul_nonneg k0 a0,m0,P0]
  have t := mul_le_mul_of_nonneg_left bT (by positivity :
    0≤(Real.sqrt 12*Real.sqrt 6*12*K^2)*ε^2)
  have h₀ := mul_le_mul_of_nonneg_left g (Real.sqrt_nonneg (C₀+3*C₀^2))
  have h₁ := mul_le_mul_of_nonneg_left R (Real.sqrt_nonneg (12:ℝ))
  have h₀' : Real.sqrt (C₀+3*C₀^2)*G≤a₀*P := h₀.trans_eq (by unfold a₀;ring)
  have h₁' : Real.sqrt 12*Rem≤a₁*(ε*U)+a₂*(ε^2*(m+a+P)) := calc
    _≤Real.sqrt 12*(Real.sqrt 6*(K*ε*U+12*K^2*ε^2*(m+2*a+4*K*P))) := h₁
    _=a₁*(ε*U)+((Real.sqrt 12*Real.sqrt 6*12*K^2)*ε^2)*(m+2*a+4*K*P) := by
      unfold a₁
      ring
    _≤a₁*(ε*U)+((Real.sqrt 12*Real.sqrt 6*12*K^2)*ε^2)*((4*K+2)*(m+a+P)) := add_le_add le_rfl t
    _=_ := by unfold a₂;ring
  have sum : m≤a₀*P+a₁*(ε*U)+a₂*(ε^2*(m+a+P)) := by
    change m≤Real.sqrt (C₀+3*C₀^2)*G+Real.sqrt 12*Rem at M
    linarith only [M,h₀',h₁']
  have h₀'' := mul_le_mul_of_nonneg_right (show a₀≤C by unfold C;linarith only [b₁,b₂]) P0
  have h₁'' := mul_le_mul_of_nonneg_right (show a₁≤C by unfold C;linarith only [b₀,b₂]) (mul_nonneg e0 U0)
  have h₂'' := mul_le_mul_of_nonneg_right (show a₂≤C by unfold C;linarith only [b₀,b₁])
    (mul_nonneg (sq_nonneg ε) (add_nonneg (add_nonneg m0 a0) P0))
  exact (sum.trans (add_le_add (add_le_add h₀'' h₁'') h₂'')).trans_eq (by ring)

end
end EMClassification
#print axioms EMClassification.norm_same_plane_D_final_budget_constant
