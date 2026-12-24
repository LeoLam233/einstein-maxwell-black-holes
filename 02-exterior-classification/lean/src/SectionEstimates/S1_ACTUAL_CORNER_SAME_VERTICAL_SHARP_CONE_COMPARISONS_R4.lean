import TOD4_TOD5_S1_ACTUAL_ROUGH_FROZEN_CONE_AND_NULL_FACE_CHORD_R4

open Set
open scoped RealInnerProductSpace
namespace EMClassification.Tod4
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At the chosen physical corner, the time axis is the genuine
vertical. A sufficiently small actual metric error both encloses
the full future cone in the almost-centred flat cone and puts all
unit test slopes just outside it in the actual timelike cone.
The two statements use exactly the same given time column. -/
theorem actualS1_corner_same_vertical_controls_both_sharp_cone_comparisons
    (ε : ℝ) (ε0 : 0<ε) :
    ∃ δ>0, ∀ B : (ℝ×E)→L[ℝ](ℝ×E)→L[ℝ]ℝ,
      (∀ v w,|B v w-(-v.1*w.1+inner ℝ v.2 w.2)| ≤ δ*‖v‖*‖w‖) →
      (∀ v, B v v≤0 → B v (1,0)<0 →
        0<v.1 ∧ ‖v.2‖≤(1+ε)*v.1) ∧
      (∀ q : E,‖q‖=1 → B (1+ε,q) (1+ε,q)<0 ∧ B (1+ε,q) (1,0)<0) := by
  let η := min ε 1
  have η0 : 0<η := lt_min ε0 zero_lt_one
  have η1 : η≤1 := min_le_right _ _
  have ηε : η≤ε := min_le_left _ _
  let δ := min (1/4) (min (η/(4*(1+η))) (ε/(4*(1+ε))))
  have δ0 : 0<δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have δ₄ : δ≤1/4 := min_le_left _ _
  have δ₁ : 0<1-δ := by linarith only [δ₄]
  have δa : δ*(1+η)≤η/4 := by
    have D : δ≤η/(4*(1+η)) := (min_le_right _ _).trans (min_le_left _ _)
    have F := (le_div_iff₀ (by positivity : 0<4*(1+η))).mp D
    nlinarith only [F]
  have δb : δ*(1+ε)≤ε/4 := by
    have D : δ≤ε/(4*(1+ε)) := (min_le_right _ _).trans (min_le_right _ _)
    have F := (le_div_iff₀ (by positivity : 0<4*(1+ε))).mp D
    nlinarith only [F]
  have Dη : 1≤(1-δ)*(1+η)^2 := by
    have D : 1≤(1-δ)*(1+η) := by linarith only [δa,η0]
    have M := mul_le_mul_of_nonneg_right D (show 0≤1+η by positivity)
    nlinarith only [M,η0]
  refine ⟨δ,δ0,fun B clos=>⟨?_,?_⟩⟩
  · intro v q Vf
    have cr := (abs_le.mp (clos v v)).1
    rw [real_inner_self_eq_norm_sq,neg_mul,←pow_two] at cr
    have out : ‖v.2‖≤(1+η)*|v.1| := by
      by_contra! wrong
      have vN : |v.1|≤‖v.2‖ := by nlinarith only [wrong,mul_nonneg η0.le (abs_nonneg v.1)]
      have nr : ‖v‖=‖v.2‖ := by rw [Prod.norm_def,Real.norm_eq_abs,max_eq_right vN]
      rw [nr] at cr
      have A : (1-δ)*‖v.2‖^2≤v.1^2 := by nlinarith only [cr,q]
      have diff : ((1+η)*|v.1|)^2<‖v.2‖^2 := by
        have L0 : 0≤(1+η)*|v.1| := by positivity
        have p0 := L0.trans_lt wrong
        have R := mul_pos (sub_pos.mpr wrong) (add_pos_of_pos_of_nonneg p0 L0)
        nlinarith only [R]
      have B₁ := mul_lt_mul_of_pos_left diff δ₁
      have B₂ := mul_le_mul_of_nonneg_right Dη (sq_nonneg |v.1|)
      nlinarith only [A,B₁,B₂,sq_abs v.1]
    have Vn : ‖v‖≤2*|v.1| := by
      rw [Prod.norm_def,Real.norm_eq_abs]
      refine max_le (by linarith only [abs_nonneg v.1]) (out.trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith only [η1]) (abs_nonneg v.1)
    have t : 0<v.1 := by
      by_contra! neg
      have K := (abs_le.mp (clos v (1,0))).1
      have eN : ‖((1:ℝ),(0:E))‖=1 := by simp [Prod.norm_def]
      rw [eN,mul_one,inner_zero_right,add_zero,mul_one] at K
      have k₁ := mul_le_mul_of_nonneg_left Vn δ0.le
      have k₂ := mul_le_mul_of_nonneg_right δ₄ (abs_nonneg v.1)
      rw [abs_of_nonpos neg] at k₁ k₂
      nlinarith only [K,k₁,k₂,neg,Vf]
    refine ⟨t,?_⟩
    rw [abs_of_pos t] at out
    exact out.trans (mul_le_mul_of_nonneg_right (by linarith only [ηε]) t.le)
  · intro q q1
    let c : ℝ×E := (1+ε,q)
    let e : ℝ×E := (1,0)
    have cN : ‖c‖=1+ε := by
      rw [Prod.norm_def]
      change max ‖(1:ℝ)+ε‖ ‖q‖=1+ε
      rw [Real.norm_eq_abs,abs_of_pos (by positivity),q1,max_eq_left (by linarith only [ε0])]
    have eN : ‖e‖=1 := by simp [e,Prod.norm_def]
    have T := (abs_le.mp (clos c c)).2
    have P := (abs_le.mp (clos c e)).2
    rw [cN, real_inner_self_eq_norm_sq] at T
    rw [cN, eN, mul_one, inner_zero_right] at P
    have Th : B c c - (-(1+ε)*(1+ε)+1)≤δ*(1+ε)*(1+ε) := by
      simpa only [c,q1,one_pow] using T
    have Ph : B c e + (1+ε)≤δ*(1+ε) := by
      simpa only [c,e,mul_one,add_zero,sub_neg_eq_add] using P
    have R := mul_le_mul_of_nonneg_right δb (show 0≤1+ε by positivity)
    have k : B c c<0 := by nlinarith only [Th,R,ε0,sq_nonneg ε]
    have l : B c e<0 := by linarith only [Ph,δb,ε0]
    exact ⟨k,l⟩

/-- Nonnegative evaluation on those same true unit test timelike
columns controls each compatible old graph's native slope. -/
theorem actualS1_same_strict_test_cone_pays_weak_graph_slope
    (A : E→L[ℝ]ℝ) (L : ℝ) (L0 : 0≤L)
    (test : ∀ e : E,‖e‖=1 → A e≤L) : ‖A‖≤L := by
  apply ContinuousLinearMap.opNorm_le_bound _ L0
  intro e
  by_cases h : e=0
  · simp [h]
  have e0 : 0<‖e‖ := norm_pos_iff.mpr h
  let u := ‖e‖⁻¹ • e
  have u1 : ‖u‖=1 := by
    rw [show u=‖e‖⁻¹ • e from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr e0),
      inv_mul_cancel₀ e0.ne']
  have Au := test u u1
  have Au' := test (-u) (by rw [norm_neg,u1])
  rw [map_neg] at Au'
  have P : ‖e‖ • u=e := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ e0.ne',one_smul]
  rw [← P,map_smul,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_pos e0]
  rw [show ‖‖e‖ • u‖=‖e‖ from congrArg norm P]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith only [Au'],Au⟩) e0.le).trans_eq (mul_comm _ _)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_corner_same_vertical_controls_both_sharp_cone_comparisons
#print axioms EMClassification.Tod4.actualS1_same_strict_test_cone_pays_weak_graph_slope
