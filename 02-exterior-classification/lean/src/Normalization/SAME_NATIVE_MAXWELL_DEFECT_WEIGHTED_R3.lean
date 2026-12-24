import TOD2_NORM_ACTUAL_TRANSVERSE_DEFECT_PRICE_R3
import Mathlib.Tactic.Positivity

/-! Feed the exact same-frame helicity defect into the
whole-plane absorption scale. Here W=R^-1-δ/2 and ε
is fixed by the plane height, not chosen pointwise. -/
namespace EMClassification
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3000000

theorem norm_same_native_Maxwell_defect_weighted
    (d₁ d₂ dw z₁ z₂ e₁ e₂ u₁ u₂:ℂ) (A₁ A₂ m₁₁ m₁₂ m₂₁ m₂₂:ℝ)
    (R ε W f N β C F M H:ℝ)
    (r0:0<R) (e0:0≤ε) (e1:ε≤1) (w0:0≤W) (fp:0≤f)
    (c0:0≤C) (F0:0≤F) (m0:0≤M) (h0:0≤H)
    (p:1/2≤N+β) (Wε:R*W≤ε) (sε:Real.sqrt f≤F*ε)
    (m₁:|m₁₁-1|≤M*ε^2) (m₂:|m₁₂|≤M*ε^2)
    (m₃:|m₂₁|≤M*ε^2) (m₄:|m₂₂-1|≤M*ε^2)
    (h₁:|A₁|≤H) (h₂:|A₂|≤H)
    (Z₁:z₁=d₁-(A₁:ℂ)*dw) (Z₂:z₂=d₂-(A₂:ℂ)*dw)
    (E₁:e₁=(m₁₁:ℂ)*z₁+(m₁₂:ℂ)*z₂) (E₂:e₂=(m₂₁:ℂ)*z₁+(m₂₂:ℂ)*z₂)
    (U₁:‖u₁‖≤C*W) (U₂:‖u₂‖≤C*W) (vel:‖dw‖≤C*W)
    (hel:e₁+Complex.I*e₂=((f/(N+β):ℝ):ℂ)*(u₁+Complex.I*u₂)) :
    ‖d₁+Complex.I*d₂‖≤(4*C*F+2*M+(2+4*M)*C)*ε*
      (W*Real.sqrt f+H/R+‖d₁‖+‖d₂‖) := by
  have p0 : 0<N+β := (by norm_num : (0:ℝ)<1/2).trans_le p
  have ratio : f/(N+β)≤2*f := by
    apply (div_le_iff₀ p0).mpr
    have q:=mul_le_mul_of_nonneg_left p fp
    nlinarith only [q]
  have uu : ‖u₁+Complex.I*u₂‖≤2*(C*W) := by
    have q := norm_add_le u₁ (Complex.I*u₂)
    rw [norm_mul,Complex.norm_I,one_mul] at q
    linarith only [q,U₁,U₂]
  have Cb : ‖e₁+Complex.I*e₂‖≤4*C*F*ε*(W*Real.sqrt f) := by
    rw [hel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg fp p0.le)]
    refine (mul_le_mul ratio uu (norm_nonneg _) (by positivity)).trans ?_
    have Fp := mul_le_mul_of_nonneg_right sε (Real.sqrt_nonneg f)
    rw [←pow_two,Real.sq_sqrt fp] at Fp
    have D := mul_le_mul_of_nonneg_left Fp (show 0≤4*C*W by positivity)
    nlinarith only [D]
  have ee : ε^2≤ε := by nlinarith only [mul_nonneg e0 (sub_nonneg.mpr e1)]
  have eee : ε^2≤1 := ee.trans e1
  have ds := norm_actual_maxwell_transverse_error_same_chart d₁ d₂ dw z₁ z₂ e₁ e₂
    A₁ A₂ m₁₁ m₁₂ m₂₁ m₂₂ (M*ε^2) H _ (by positivity) h0 h₁ h₂ m₁ m₂ m₃ m₄
    Z₁ Z₂ E₁ E₂ Cb
  have Y : 2*(M*ε^2)*(‖d₁‖+‖d₂‖)≤2*M*ε*(‖d₁‖+‖d₂‖) := by
    have a := mul_le_mul_of_nonneg_left ee (show 0≤2*M*(‖d₁‖+‖d₂‖) by positivity)
    nlinarith only [a]
  have Z : (2+4*(M*ε^2))*H*‖dw‖≤(2+4*M)*C*ε*(H/R) := by
    have a := mul_le_mul_of_nonneg_left eee (show 0≤4*M by positivity)
    have b := mul_le_mul (show 2+4*(M*ε^2)≤2+4*M by nlinarith only [a])
      vel (norm_nonneg _) (show 0≤2+4*M by positivity)
    have c : H*W≤ε*(H/R) := by
      have xd : W≤ε/R := (le_div_iff₀ r0).2 (by rw [mul_comm W R];exact Wε)
      have md := mul_le_mul_of_nonneg_left xd h0
      exact md.trans_eq (by ring)
    have bc := mul_le_mul_of_nonneg_right b h0
    have cc := mul_le_mul_of_nonneg_left c (show 0≤(2+4*M)*C by positivity)
    nlinarith only [bc,cc]
  have K : 0≤W*Real.sqrt f+H/R+‖d₁‖+‖d₂‖ := by positivity
  have a := mul_le_mul_of_nonneg_left
    (show W*Real.sqrt f≤W*Real.sqrt f+H/R+‖d₁‖+‖d₂‖ by
      linarith [show 0≤H/R by positivity,norm_nonneg d₁,norm_nonneg d₂])
    (show 0≤4*C*F*ε by positivity)
  have b := mul_le_mul_of_nonneg_left
    (show ‖d₁‖+‖d₂‖≤W*Real.sqrt f+H/R+‖d₁‖+‖d₂‖ by linarith [show 0≤W*Real.sqrt f+H/R by positivity])
    (show 0≤2*M*ε by positivity)
  have c := mul_le_mul_of_nonneg_left
    (show H/R≤W*Real.sqrt f+H/R+‖d₁‖+‖d₂‖ by linarith [show 0≤W*Real.sqrt f by positivity,norm_nonneg d₁,norm_nonneg d₂])
    (show 0≤(2+4*M)*C*ε by positivity)
  nlinarith only [ds,Y,Z,a,b,c,K]

end
end EMClassification
#print axioms EMClassification.norm_same_native_Maxwell_defect_weighted
