import TOD2_NORM_BOUNDED_DENOMINATOR_TWO_JETS_R3
import TOD2_NORM_FAR_INVERSE_PRICE_R2

/-! Actual q_a=b_a/b_z on the physical outer region.
The threshold is chosen once to make b_z≥1/2.  The zeroth
order keeps the decay of b_a itself, and two differentiated
orders are obtained from the actual quotient. -/
namespace EMClassification
open Set Filter Function
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option maxRecDepth 4330
set_option maxHeartbeats 2400000
local notation "E" => SpaceModel
local notation "D" => normActualOrdinaryPartial

def normActualTransverseShiftRatio (b : E→Ix3→ℝ) (x : E) (i : Fin 2) : ℝ :=
  b x i.castSucc/b x (2:Ix3)

theorem norm_actual_outer_shift_ratio_O2 (b : E→Ix3→ℝ) (R C δ : ℝ)
    (c0 : 0<C) (d0 : 0<δ)
    (H : ∀x:E,R<‖x‖→∀i:Ix3,NormWeightedCartesianJet (fun y=>b y i)
      (if i=2 then 1 else 0) x
      (C*‖x‖^(-δ:ℝ)) (C*‖x‖^(-1-δ:ℝ)) (C*‖x‖^(-2-δ:ℝ))) :
    ∃R'≥max R 1,∃C'>0,∀x:E,R'<‖x‖→
      (1/2:ℝ)≤b x (2:Ix3) ∧
      ∀i:Fin 2,NormWeightedCartesianJet (fun y=>normActualTransverseShiftRatio b y i) 0 x
        (C'*‖x‖^(-δ:ℝ)) (C'*‖x‖^(-1-δ:ℝ)) (C'*‖x‖^(-2-δ:ℝ)) := by
  have l : Tendsto (fun r:ℝ=>C*r^(-δ:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop d0).const_mul C
  obtain ⟨W,hW⟩ := eventually_atTop.mp
    (l.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num)))
  let J := 2+4*C+(16*C ^ 2+4*C)
  let K := 2*C+4*C*J
  have J0 : 0≤J := by dsimp [J];positivity
  have k0 : 0<K := by dsimp [K];positivity
  refine ⟨max (max R 1) W,le_max_left _ _,K,k0,fun x hx=>?_⟩
  have rx : R<‖x‖ := ((le_max_left R 1).trans (le_max_left _ _)).trans_lt hx
  have xW : W≤‖x‖ := (le_max_right _ _).trans hx.le
  let r := ‖x‖
  let w₀ := r^(-δ:ℝ)
  let w := r^(-1-δ:ℝ)
  let z := r^(-2-δ:ℝ)
  have one : 1≤r := ((le_max_right R 1).trans (le_max_left _ _)).trans hx.le
  have W₀ : 0≤w₀ := Real.rpow_nonneg (norm_nonneg _) _
  have W₁ : w₀≤1 := Real.rpow_le_one_of_one_le_of_nonpos one (by linarith only [d0])
  have pw := norm_original_AF_power_products r δ one d0
  let d := fun y=>b y (2:Ix3)
  have B := H x rx 2
  have Bb : |d x-1|≤C*w₀ := by simpa only [d,ite_true] using B.value
  have d0' : 1/2≤d x := by
    have t := (abs_le.mp Bb).1
    have q := hW r xW
    linarith only [t,q]
  refine ⟨d0',fun i=>?_⟩
  let a := fun y=>b y i.castSucc
  let f := fun y=>normActualTransverseShiftRatio b y i
  have trueA := H x rx i.castSucc
  have neq : i.castSucc≠(2:Ix3) := by fin_cases i <;> decide
  have av : |a x|≤C*w₀ := by simpa only [a,neq,ite_false,sub_zero] using trueA.value
  have pinv : 0<(d x)⁻¹ := inv_pos.mpr (lt_of_lt_of_le (by norm_num) d0')
  have inv2 : (d x)⁻¹≤2 := by
    rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) d0') (by norm_num : (0:ℝ)<2)]
    norm_num at d0' ⊢
    exact d0'
  have fval : |f x-0|≤K*w₀ := by
    simp only [sub_zero]
    change |a x*(d x)⁻¹|≤_
    rw [abs_mul,abs_of_pos pinv]
    have lower : 2*C ≤ K := le_add_of_nonneg_right (by positivity)
    calc
      |a x| * (d x)⁻¹ ≤ (C*w₀)*2 := mul_le_mul av inv2 pinv.le (mul_nonneg c0.le W₀)
      _=(2*C)*w₀ := by ring
      _≤K*w₀ := mul_le_mul_of_nonneg_right lower W₀
  have A (j l : Ix3) : NormActualTwoJetBudget a x (endUnitAxis j) (endUnitAxis l) C w z :=
    ⟨trueA.reg,av.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left W₁ c0.le),
      trueA.first j,trueA.first l,trueA.second j l⟩
  have I (j l : Ix3) : NormActualTwoJetBudget (fun y=>(d y)⁻¹) x
      (endUnitAxis j) (endUnitAxis l) J w z :=
    norm_original_inverse_ordinary_scalar_price d x (endUnitAxis j) (endUnitAxis l)
      B.reg C w z c0.le pw.1 pw.2.1 pw.2.2 d0' (B.first j) (B.first l) (B.second j l)
  have budget (j l : Ix3) : NormActualTwoJetBudget f x (endUnitAxis j) (endUnitAxis l) (4*C*J) w z :=
    (A j l).mul c0.le J0 pw.1 pw.2.1 pw.2.2 (I j l)
  have Csmall : 4*C*J≤K := by dsimp [K];linarith only [c0]
  exact ⟨(budget 0 0).reg,fval,fun j=>(budget j j).du.trans (mul_le_mul_of_nonneg_right Csmall pw.1),
    fun j l=>(budget j l).second.trans (mul_le_mul_of_nonneg_right Csmall pw.2.1)⟩

end
end EMClassification
#print axioms EMClassification.norm_actual_outer_shift_ratio_O2

