import TOD2_NORM_TRANSVERSE_ACTUAL_GRAM_ROOT_R3
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Quantitative closeness of the original positive Gram
normalization. One fixed cube gives one constant for all
transverse physical points, without selecting eigenvectors. -/
namespace EMClassification
open Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 4100
set_option maxHeartbeats 1750000

theorem norm_transverse_gram_inverse_root_uniform_close
    (a b c ε : ℝ) (ε0 : 0≤ε) (e8 : ε≤1/8)
    (ha : |a-1|≤ε) (hb : |b|≤ε) (hc : |c-1|≤ε) :
    0<a ∧ 0<c ∧ 0<a*c-b^2 ∧
      ∀i j:Fin 2,|normTransverseGramInverseRoot a b c i j-(1:TransverseMatrix) i j|≤36*ε := by
  have ai := abs_le.mp ha
  have ci := abs_le.mp hc
  have a0 : 0<a := by linarith only [ai.1,e8]
  have c0 : 0<c := by linarith only [ci.1,e8]
  have c9 : |c|≤9/8 := by rw [abs_of_pos c0];linarith only [ci.2,e8]
  have bSq : b^2≤ε/8 := by
    have Q := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at Q
    nlinarith only [Q,mul_le_mul_of_nonneg_right e8 ε0]
  have det : |(a*c-b^2)-1|≤3*ε := by
    have B : |(a-1)*c|≤(9/8)*ε := by
      rw [abs_mul]
      exact (mul_le_mul ha c9 (abs_nonneg _) ε0).trans_eq (mul_comm _ _)
    have R := (abs_sub ((a-1)*c+(c-1)) (b^2)).trans
      (add_le_add (abs_add_le ((a-1)*c) (c-1)) le_rfl)
    rw [abs_of_nonneg (sq_nonneg b)] at R
    rw [show (a*c-b^2)-1=(a-1)*c+(c-1)-b^2 by ring]
    exact R.trans (by linarith only [B,hc,bSq,ε0])
  have d := abs_le.mp det
  have pD : 0<a*c-b^2 := by linarith only [d.1,e8]
  let s := normTransverseGramDiscriminant a b c
  let t := normTransverseGramTraceRoot a b c
  have s0 : 0<s := Real.sqrt_pos.2 pD
  have ss : s^2=a*c-b^2 := Real.sq_sqrt pD.le
  have s2 : s≤2 := by nlinarith only [s0,ss,d.2,e8]
  have sh : 1/2≤s := by nlinarith only [s0,ss,d.1,e8]
  have S : |s-1|≤3*ε := by
    have h : |s-1| * (s+1)≤3*ε := by
      rw [←abs_of_pos (by linarith : 0<s+1),←abs_mul]
      rw [show (s-1)*(s+1)=(a*c-b^2)-1 by nlinarith only [ss]]
      exact det
    have Z := mul_le_mul_of_nonneg_left (show 1≤s+1 by linarith only [s0]) (abs_nonneg (s-1))
    linarith only [h,Z]
  have pt : 0<a+c+2*s := by linarith only [a0,c0,s0]
  have t0 : 0<t := Real.sqrt_pos.2 pt
  have tt : t^2=a+c+2*s := Real.sq_sqrt pt.le
  have t1 : 1≤t := by nlinarith only [a0,c0,sh,t0,tt]
  have H : |t^2-4|≤8*ε := by
    rw [show t^2-4=(a-1)+(c-1)+2*(s-1) by linarith only [tt]]
    have P := (abs_add_le ((a-1)+(c-1)) (2*(s-1))).trans
      (add_le_add (abs_add_le (a-1) (c-1)) le_rfl)
    rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))] at P
    exact P.trans (by linarith only [ha,hc,S])
  have T : |t-2|≤4*ε := by
    have P : |t-2| * (t+2)≤8*ε := by
      rw [←abs_of_pos (by linarith : 0<t+2),←abs_mul]
      convert H using 1; ring
    have K := mul_le_mul_of_nonneg_left (show 2≤t+2 by linarith only [t0]) (abs_nonneg (t-2))
    linarith only [P,K]
  have σ : 1/2≤s*t := by
    calc
      _=1/2*1 := (mul_one _).symm
      _≤s*t := mul_le_mul sh t1 zero_le_one s0.le
  have σp : 0<s*t := mul_pos s0 t0
  have st : |s*t-2|≤14*ε := by
    rw [show s*t-2=s*(t-2)+2*(s-1) by ring]
    have B := abs_add_le (s*(t-2)) (2*(s-1))
    rw [abs_mul,abs_mul,abs_of_pos s0,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at B
    have Q := mul_le_mul s2 T (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
    linarith only [B,Q,S]
  have diag (x : ℝ) (hx : |x-1|≤ε) : |(s*t)⁻¹*(x+s)-1|≤36*ε := by
    have M : |(x+s)-s*t|≤18*ε := by
      rw [show x+s-s*t=(x-1)+(s-1)-(s*t-2) by ring]
      have V := (abs_sub ((x-1)+(s-1)) (s*t-2)).trans
        (add_le_add (abs_add_le (x-1) (s-1)) le_rfl)
      linarith only [V,hx,S,st]
    rw [show (s*t)⁻¹*(x+s)-1=((x+s)-s*t)/(s*t) by field_simp [σp.ne'],abs_div,abs_of_pos σp,
      div_le_iff₀ σp]
    have W := mul_le_mul_of_nonneg_left σ (by positivity : 0≤36*ε)
    linarith only [M,W]
  have off : |(s*t)⁻¹*(-b)|≤36*ε := by
    rw [inv_mul_eq_div,abs_div,abs_neg,abs_of_pos σp,div_le_iff₀ σp]
    have W := mul_le_mul_of_nonneg_left σ (by positivity : 0≤36*ε)
    linarith only [hb,W,ε0]
  refine ⟨a0,c0,pD,fun i j=>?_⟩
  fin_cases i <;> fin_cases j
  · exact diag c hc
  · change |(s*t)⁻¹*(-b)-0|≤36*ε
    simpa only [sub_zero] using off
  · change |(s*t)⁻¹*(-b)-0|≤36*ε
    simpa only [sub_zero] using off
  · exact diag a ha

end
end EMClassification
#print axioms EMClassification.norm_transverse_gram_inverse_root_uniform_close

