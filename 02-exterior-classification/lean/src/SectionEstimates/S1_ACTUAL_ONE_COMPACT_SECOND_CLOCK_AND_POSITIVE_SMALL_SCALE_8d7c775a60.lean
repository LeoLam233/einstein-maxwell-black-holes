import TOD4_TOD5_S1_ACTUAL_TRUE_SINH_DEFORMATION_PAYS_ONE_UNIFORM_POSITIVE_MARGIN_ON_THE_MOVED_CONE

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology
noncomputable section

set_option maxHeartbeats 3000000 in
/-- Quantitative choice for the original compact graph. The
large sinh parameter is chosen before the small height
scale; neither is chosen separately point by point. The
four simultaneous inequalities retain the original band,
the future sign across the moved cone, the old-observer
push, and the positive coefficient of the old conormal. -/
theorem actualS1_one_uniform_sinh_parameter_and_scale_pay_all_compact_original_height_movement_prices
    (c L B C T δ κ : ℝ) (c₀ : 0<c) (L₀ : 0≤L) (B₀ : 0≤B) (C₀ : 0≤C)
    (_T₀ : 0≤T) (δ₀ : 0<δ) (κ₀ : 0<κ) :
    ∃ a>0,4*L≤a*c∧∃ ε₀>0,∀ ε∈Ioo (0:ℝ) ε₀,∀ t b : ℝ,|t|≤T→|b|≤B→
      let d := ε*|Real.sinh (a*t)|
      let k := ε*a*Real.cosh (a*t)
      d≤δ∧C*d≤κ∧L*d≤1/2∧(1/2:ℝ)≤1-k*b := by
  let a := 4*L/c+1
  have a₀ : 0<a := by
    dsimp [a]
    positivity
  have large : 4*L≤a*c := by
    have out := div_mul_cancel₀ (4*L) c₀.ne'
    dsimp only [a]
    rw [add_mul,one_mul,out]
    exact le_add_of_nonneg_right c₀.le
  obtain ⟨D,Db⟩ := (isCompact_Icc (a:= -(a*T)) (b:=a*T)).exists_bound_of_continuousOn
    Real.continuous_cosh.continuousOn
  let M := max 1 D
  have M₀ : 0<M := zero_lt_one.trans_le (le_max_left _ _)
  let ρ := min δ (min (κ/(C+1)) ((1/2)/(L+1)))
  have ρ₀ : 0<ρ := lt_min δ₀ (lt_min (div_pos κ₀ (by linarith only [C₀]))
    (div_pos (by norm_num) (by linarith only [L₀])))
  let ε₀ := min (ρ/M) ((1/2)/(M*(a*B+1)))
  have eps : 0<ε₀ := lt_min (div_pos ρ₀ M₀)
    (div_pos (by norm_num) (mul_pos M₀ (by positivity)))
  refine ⟨a,a₀,large,ε₀,eps,?_⟩
  intro ε Ee t b tT bB d k
  have εP : 0≤ε := Ee.1.le
  have εM : ε*M≤ρ := (le_div_iff₀ M₀).mp (Ee.2.le.trans (min_le_left _ _))
  have εB : (ε*M)*(a*B+1)≤1/2 := by
    rw [mul_assoc]
    exact (le_div_iff₀ (mul_pos M₀ (by positivity))).mp (Ee.2.le.trans (min_le_right _ _))
  have theta : a*t∈Icc (-(a*T)) (a*T) := by
    have X := abs_le.mp tT
    exact ⟨by rw [←mul_neg]; exact mul_le_mul_of_nonneg_left X.1 a₀.le,
      mul_le_mul_of_nonneg_left X.2 a₀.le⟩
  have CB : Real.cosh (a*t)≤M := by
    have h := Db (a*t) theta
    rw [Real.norm_eq_abs,abs_of_pos (Real.cosh_pos (a*t))] at h
    exact h.trans (le_max_right _ _)
  have SC : |Real.sinh (a*t)|≤Real.cosh (a*t) := by
    rw [abs_le]
    have H := Real.cosh_sq_sub_sinh_sq (a*t)
    have P := Real.cosh_pos (a*t)
    constructor <;> nlinarith only [H,P]
  have dM : d≤ε*M := mul_le_mul_of_nonneg_left (SC.trans CB) εP
  have dr : d≤ρ := dM.trans εM
  have dc : d≤κ/(C+1) := dr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have dl : d≤(1/2)/(L+1) := dr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have dn : 0≤d := mul_nonneg εP (abs_nonneg _)
  have cBound : C*d≤κ := by
    have V := (le_div_iff₀ (show 0<C+1 by linarith only [C₀])).mp dc
    nlinarith only [V,dn]
  have lBound : L*d≤1/2 := by
    have V := (le_div_iff₀ (show 0<L+1 by linarith only [L₀])).mp dl
    nlinarith only [V,dn]
  have kb : k*b≤1/2 := by
    have A : 0≤ε*a*Real.cosh (a*t) := by positivity
    have h : k*b≤ε*a*Real.cosh (a*t)*B :=
      mul_le_mul_of_nonneg_left ((le_abs_self b).trans bB) A
    have BB : ε*a*Real.cosh (a*t)*B≤(ε*M)*(a*B) := by
      have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left CB εP)
        (mul_nonneg a₀.le B₀)
      nlinarith only [H]
    have Q : (ε*M)*(a*B)≤1/2 := by
      nlinarith only [εB,mul_nonneg εP M₀.le]
    exact (h.trans BB).trans Q
  exact ⟨dr.trans (min_le_left _ _),cBound,lBound,by linarith only [kb]⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_one_uniform_sinh_parameter_and_scale_pay_all_compact_original_height_movement_prices
