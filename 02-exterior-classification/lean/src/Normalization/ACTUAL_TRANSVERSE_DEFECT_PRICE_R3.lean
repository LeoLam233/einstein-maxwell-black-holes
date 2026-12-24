import TOD2_NORM_ACTUAL_NEAR_NULL_MAXWELL

/-! Return from the physical orthonormal horizontal pair to the
actual lifted planar derivatives of the same Maxwell scalar.
Only the shift A and frame error M−I are paid; no separate
transverse derivative or approximate field is substituted. -/
namespace EMClassification
open scoped ComplexConjugate
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 2200000

theorem norm_actual_maxwell_transverse_error_same_chart
    (d₁ d₂ dw z₁ z₂ e₁ e₂ : ℂ) (A₁ A₂ m₁₁ m₁₂ m₂₁ m₂₂ ε H B : ℝ)
    (hε : 0≤ε) (_hH : 0≤H)
    (a₁ : |A₁|≤H) (a₂ : |A₂|≤H)
    (m₁ : |m₁₁-1|≤ε) (m₂ : |m₁₂|≤ε) (m₃ : |m₂₁|≤ε) (m₄ : |m₂₂-1|≤ε)
    (r₁ : z₁=d₁-(A₁:ℂ)*dw) (r₂ : z₂=d₂-(A₂:ℂ)*dw)
    (E₁ : e₁=(m₁₁:ℂ)*z₁+(m₁₂:ℂ)*z₂) (E₂ : e₂=(m₂₁:ℂ)*z₁+(m₂₂:ℂ)*z₂)
    (charge : ‖e₁+Complex.I*e₂‖≤B) :
    ‖d₁+Complex.I*d₂‖ ≤ B+2*ε*(‖d₁‖+‖d₂‖)+(2+4*ε)*H*‖dw‖ := by
  have W₁ : ‖(A₁:ℂ)*dw‖≤H*‖dw‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right a₁ (norm_nonneg _)
  have W₂ : ‖(A₂:ℂ)*dw‖≤H*‖dw‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right a₂ (norm_nonneg _)
  have Z₁ : ‖z₁‖≤‖d₁‖+H*‖dw‖ := by rw [r₁]; exact (norm_sub_le _ _).trans (add_le_add_right W₁ _)
  have Z₂ : ‖z₂‖≤‖d₂‖+H*‖dw‖ := by rw [r₂]; exact (norm_sub_le _ _).trans (add_le_add_right W₂ _)
  have p (a : ℝ) (z : ℂ) (ha : |a|≤ε) : ‖(a:ℂ)*z‖≤ε*‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  have q₁ : ‖e₁-z₁‖≤ε*(‖z₁‖+‖z₂‖) := by
    rw [E₁,show (m₁₁:ℂ)*z₁+(m₁₂:ℂ)*z₂-z₁=
      ((m₁₁-1:ℝ):ℂ)*z₁+(m₁₂:ℂ)*z₂ by push_cast;ring]
    exact (norm_add_le _ _).trans ((add_le_add (p _ _ m₁) (p _ _ m₂)).trans_eq (by ring))
  have q₂ : ‖e₂-z₂‖≤ε*(‖z₁‖+‖z₂‖) := by
    rw [E₂,show (m₂₁:ℂ)*z₁+(m₂₂:ℂ)*z₂-z₂=
      (m₂₁:ℂ)*z₁+((m₂₂-1:ℝ):ℂ)*z₂ by push_cast;ring]
    exact (norm_add_le _ _).trans ((add_le_add (p _ _ m₃) (p _ _ m₄)).trans_eq (by ring))
  have r : d₁+Complex.I*d₂=(e₁+Complex.I*e₂)-
      ((e₁-z₁)+Complex.I*(e₂-z₂))+
      ((A₁:ℂ)*dw+Complex.I*((A₂:ℂ)*dw)) := by rw [r₁,r₂]; ring
  rw [r]
  have T₁ : ‖(e₁-z₁)+Complex.I*(e₂-z₂)‖≤
      ε*(‖z₁‖+‖z₂‖)+ε*(‖z₁‖+‖z₂‖) := by
    refine (norm_add_le _ _).trans (add_le_add q₁ ?_)
    rwa [norm_mul,Complex.norm_I,one_mul]
  have T₂ : ‖(A₁:ℂ)*dw+Complex.I*((A₂:ℂ)*dw)‖≤H*‖dw‖+H*‖dw‖ := by
    refine (norm_add_le _ _).trans (add_le_add W₁ ?_)
    rwa [norm_mul,Complex.norm_I,one_mul]
  have K := ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
    |>.trans (add_le_add (add_le_add charge T₁) T₂)
  have z := mul_le_mul_of_nonneg_left (add_le_add Z₁ Z₂) hε
  nlinarith only [K,z]

theorem norm_real_same_maxwell_defect_pays_lapse
    (N β f : ℝ) (gap : N^2-β^2=f) (hp : 0<N+β) (P Q : ℂ)
    (m : ℝ) (fu : 0≤f) (h : ‖P‖≤m ∧ ‖Q‖≤m) :
    ‖((N:ℂ)*P-Complex.I*β*Q)+Complex.I*((N:ℂ)*Q+Complex.I*β*P)‖≤2*(f/(N+β))*m := by
  rw [killingTail_transverse_maxwell N β f gap hp]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg fu hp.le)]
  have W : ‖P+Complex.I*Q‖≤2*m := by
    refine (norm_add_le P (Complex.I*Q)).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul]
    linarith only [h.1,h.2]
  exact (mul_le_mul_of_nonneg_left W (div_nonneg fu hp.le)).trans_eq (by ring)

end
end EMClassification
#print axioms EMClassification.norm_actual_maxwell_transverse_error_same_chart
#print axioms EMClassification.norm_real_same_maxwell_defect_pays_lapse
