import TOD2_NORM_TRUE_PLANAR_G_F_CARRIER_READS_COLLAR_R3
import TOD2_NORM_TRUE_PLANE_PHYSICAL_STOKES_TWIST_ROW_R2
import TOD2_NORM_TRUE_FIELD_MIXED_PHYSICAL_POINT_RECEIPT_R4
import TOD2_NORM_TRUE_PLANE_RAW_PHASE_OPEN_SUPPORT_R3

/-! Convert the physical tilt, lapse, and native twist bounds to
the shared r-weighted whole-plane circulation estimate. Here the
weaker positive-lapse price \(p\) and the unsquared tilt price are
kept separate, so no lower bound on the lapse is assumed. -/
namespace EMClassification
open Set Filter Function Matrix RadialLiftIVP Tod4
open scoped Topology ContDiff Matrix ComplexConjugate
noncomputable section
set_option maxRecDepth 4830
set_option maxHeartbeats 4350000
local notation "E" => SpaceModel
local notation "X" => NormPlane
local notation "U" => NormTransverseCylinder
local notation "w" => normTransverseVerticalDirection
local notation "d" => normActualOrdinaryPartial

theorem norm_true_plane_calibrate_uniform_first_second_row_prices
    (R r δ K L:ℝ) (r0:0<R) (_r1:1≤R) (_d0:0<δ) (k:1≤K) (l0:0≤L)
    (wt:∀n≥(0:ℝ),r^(-n-δ:ℝ)≤2^(n+δ)*R^(-n-δ:ℝ))
    (wφ:r^(-1-δ/2:ℝ)≤2^(1+δ/2:ℝ)*R^(-1-δ/2:ℝ)) :
    let A := (1+L)*(K*(1+2^δ+2^(1+δ:ℝ)+2^(2+δ:ℝ)+2^(1+δ/2:ℝ)))+1
    1≤A ∧ K≤A ∧ L≤A ∧
    K*r^(-δ:ℝ)≤A*R^(-δ:ℝ) ∧
    K*r^(-1-δ:ℝ)≤A*R^(-1-δ:ℝ) ∧
    R*(K*r^(-1-δ:ℝ))≤A*R^(-δ:ℝ) ∧
    R^2*(K*r^(-2-δ:ℝ))≤A*R^(-δ:ℝ) ∧
    K*r^(-1-δ/2:ℝ)≤A*R^(-1-δ/2:ℝ) ∧
    (1+L)*(K*2^(1+δ/2:ℝ))≤A ∧
    Real.sqrt (K*2^δ)≤A ∧
    (L+K*2^δ)*R^(-δ:ℝ)≤A*R^(-δ:ℝ) := by
  intro A
  have k0 : 0≤K := zero_le_one.trans k
  have h₀ : 0≤(2:ℝ)^δ := Real.rpow_nonneg (by norm_num) _
  have h₁ : 0≤(2:ℝ)^(1+δ:ℝ) := Real.rpow_nonneg (by norm_num) _
  have h₂ : 0≤(2:ℝ)^(2+δ:ℝ) := Real.rpow_nonneg (by norm_num) _
  have hₕ : 0≤(2:ℝ)^(1+δ/2:ℝ) := Real.rpow_nonneg (by norm_num) _
  let B := 1+(2:ℝ)^δ+2^(1+δ:ℝ)+2^(2+δ:ℝ)+2^(1+δ/2:ℝ)
  have b : 1≤B := by unfold B;linarith only [h₀,h₁,h₂,hₕ]
  have b₀ : 2^δ≤B := by unfold B;linarith only [h₁,h₂,hₕ]
  have b₁ : 2^(1+δ:ℝ)≤B := by unfold B;linarith only [h₀,h₂,hₕ]
  have b₂ : 2^(2+δ:ℝ)≤B := by unfold B;linarith only [h₀,h₁,hₕ]
  have bₕ : 2^(1+δ/2:ℝ)≤B := by unfold B;linarith only [h₀,h₁,h₂]
  have kb : K≤K*B := by simpa only [mul_one] using (mul_le_mul_of_nonneg_left b k0)
  have Lb : L≤L*(K*B) := by simpa only [mul_one] using (mul_le_mul_of_nonneg_left (k.trans kb) l0)
  have Aex : A=K*B+L*(K*B)+1 := by unfold A B;ring
  have da : K*B≤A := by rw [Aex];linarith only [l0,Lb]
  have ka := kb.trans da
  have q₀ := (mul_le_mul_of_nonneg_left b₀ k0).trans da
  have q₁ := (mul_le_mul_of_nonneg_left b₁ k0).trans da
  have q₂ := (mul_le_mul_of_nonneg_left b₂ k0).trans da
  have qₕ := (mul_le_mul_of_nonneg_left bₕ k0).trans da
  have pay (n:ℝ) (n0:0≤n) (p:K*2^(n+δ)≤A) :
      K*r^(-n-δ:ℝ)≤A*R^(-n-δ:ℝ) := calc
    _≤K*(2^(n+δ)*R^(-n-δ:ℝ)) := mul_le_mul_of_nonneg_left (wt n n0) k0
    _=(K*2^(n+δ))*R^(-n-δ:ℝ) := by ring
    _≤_ := mul_le_mul_of_nonneg_right p (Real.rpow_nonneg r0.le _)
  have d₀ := pay 0 le_rfl (by simpa only [zero_add] using q₀)
  have d₁ := pay 1 (by norm_num) q₁
  have d₂ := pay 2 (by norm_num) q₂
  have pwr := norm_actual_true_plane_weight_times_powers R δ r0
  have hs : Real.sqrt (K*2^δ)≤K*2^δ+1 := by
    have u := Real.sq_sqrt (mul_nonneg k0 h₀)
    nlinarith only [u,sq_nonneg (Real.sqrt (K*2^δ)-(1:ℝ)/2)]
  refine ⟨k.trans ka,ka,by rw [Aex];linarith only [Lb,k.trans kb],
    by simpa only [neg_zero,zero_sub] using d₀,d₁,
    (mul_le_mul_of_nonneg_left d₁ r0.le).trans_eq (by rw [mul_left_comm,pwr.1]),
    (mul_le_mul_of_nonneg_left d₂ (sq_nonneg R)).trans_eq (by rw [mul_left_comm,pwr.2.1]),?_ ,?_,?_,?_⟩
  · calc
      _≤K*(2^(1+δ/2:ℝ)*R^(-1-δ/2:ℝ)) := mul_le_mul_of_nonneg_left wφ k0
      _=(K*2^(1+δ/2:ℝ))*R^(-1-δ/2:ℝ) := by ring
      _≤_ := mul_le_mul_of_nonneg_right qₕ (Real.rpow_nonneg r0.le _)
  · have aa := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bₕ k0) (show 0≤1+L by linarith only [l0])
    exact aa.trans (by change (1+L)*(K*B)≤(1+L)*(K*B)+1;linarith)
  · exact hs.trans (by rw [Aex];linarith only [mul_le_mul_of_nonneg_left b₀ k0,l0,Lb])
  · exact mul_le_mul_of_nonneg_right (by rw [Aex];linarith only [mul_le_mul_of_nonneg_left b₀ k0,Lb])
      (Real.rpow_nonneg r0.le _)

theorem norm_true_plane_Maxwell_mixed_vertical_price
    (R δ K L Xₘ:ℝ) (r0:0<R) (_k:0≤K) (l:8*L≤K) (u:0≤Xₘ) :
    R*(8*(L*R^(-1-δ/2:ℝ))*Xₘ)≤K*R^(-δ/2:ℝ)*Xₘ := by
  have p := (norm_actual_true_plane_weight_times_powers R δ r0).2.2
  calc
    _=(8*L)*(R*R^(-1-δ/2:ℝ))*Xₘ := by ring
    _=(8*L)*R^(-δ/2:ℝ)*Xₘ := by rw [p]
    _≤_ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l (Real.rpow_nonneg r0.le _)) u

end
end EMClassification
#print axioms EMClassification.norm_true_plane_calibrate_uniform_first_second_row_prices
#print axioms EMClassification.norm_true_plane_Maxwell_mixed_vertical_price
