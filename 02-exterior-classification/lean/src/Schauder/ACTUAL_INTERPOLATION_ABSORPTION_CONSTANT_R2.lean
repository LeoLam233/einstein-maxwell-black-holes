import TOD4_SCHAUDER_ACTUAL_SMOOTH_BUFFERED_LOWER_PRICES_R2
import TOD4_SCHAUDER_ACTUAL_NORMALIZED_FIXED_QUANTITATIVE_R4

/-! The same fixed radial multiplier and absorption coefficient are
chosen before the original normalized height and Hessian bounds. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_choose_one_interpolation_t
    (α L δ : ℝ) (α₁ : α<1) (L₀ : 0≤L) (δ₀ : 0<δ) :
    ∃ t>0,t≤1/2 ∧ L*t^(1-α)≤δ := by
  let p := 1-α
  have p₀ : 0<p := sub_pos.mpr α₁
  let s := (δ/(L+1))^(1/p)
  have L₁ : 0<L+1 := by positivity
  have r₀ : 0<δ/(L+1) := div_pos δ₀ L₁
  have s₀ : 0<s := Real.rpow_pos_of_pos r₀ _
  let t := min (1/2) s
  have t₀ : 0<t := lt_min (by norm_num) s₀
  have tse : t≤s := min_le_right _ _
  have sp : s^p=δ/(L+1) := by
    unfold s
    rw [←Real.rpow_mul r₀.le,show 1/p*p=1 by field_simp [p₀.ne'],Real.rpow_one]
  refine ⟨t,t₀,min_le_left _ _,?_⟩
  have e := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t₀.le tse p₀.le) L₀
  change L*t^p≤δ
  rw [sp] at e
  refine e.trans ?_
  calc
    _ ≤ (L+1)*(δ/(L+1)) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) r₀.le
    _ = _ := by field_simp [L₁.ne']

theorem actualGraph_fixed_Schauder_lower_terms_absorb
    (α D S B δ : ℝ) (α₁ : α<1)
    (D₀ : 0≤D) (S₀ : 0≤S) (B₀ : 0≤B) (δ₀ : 0<δ) :
    ∃ t>0,t≤1/2 ∧ ∃ C≥0,∀ M G K : ℝ,0≤M→0≤G→0≤K→
      let V := 4*(M/(t*t^α))+6*(K*t^(1-α))
      let U := 2*M+3*V
      2*D*S*(G+B*(U+V))≤C*(G+M)+δ*K := by
  obtain ⟨t,t₀,t₁,c⟩ := actualGraph_choose_one_interpolation_t α (48*D*S*B) δ α₁ (by positivity) δ₀
  let Cg := 2*D*S
  let Cm := 2*D*S*B*(2+16/(t*t^α))
  have Cg₀ : 0≤Cg := by dsimp [Cg]; positivity
  have Cm₀ : 0≤Cm := by dsimp [Cm]; positivity
  refine ⟨t,t₀,t₁,Cg+Cm,add_nonneg Cg₀ Cm₀,?_⟩
  intro M G K M₀ G₀ K₀ V U
  have h : (48*D*S*B*t^(1-α))*K≤δ*K := mul_le_mul_of_nonneg_right c K₀
  have hGM : Cg*G+Cm*M≤(Cg+Cm)*(G+M) := by
    nlinarith only [mul_nonneg Cg₀ M₀,mul_nonneg Cm₀ G₀]
  calc
    _ = Cg*G+Cm*M+(48*D*S*B*t^(1-α))*K := by
      dsimp [U,V,Cg,Cm]
      ring
    _ ≤ (Cg+Cm)*(G+M)+δ*K := add_le_add hGM h

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_choose_one_interpolation_t
#print axioms EMClassification.Tod4.actualGraph_fixed_Schauder_lower_terms_absorb
