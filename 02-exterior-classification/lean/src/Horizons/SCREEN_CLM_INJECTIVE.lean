import TOD6_ACTUAL_HORIZON_COMPACT_BOOST_SUBSEQ_R3
import TOD6_HORIZON_EXP_SCREEN_PARAMETER_CLM_R3

open Set Filter Function
namespace EMClassification
noncomputable section

/-- Injectivity of the exact limiting null-parameter CLM.
After reading the two screen coefficients, the remaining null
coefficient is fixed by the nonzero timelike pairing. -/
theorem horizonScreenParameter_injective_of_gram
    (B : ChartBilinear) (hSym : ∀ a b, B a b = B b a)
    (T K U V : SpaceTimeModel) (h : HorizonScreenGram B T K U V) :
    Injective (horizonScreenParameterCLM K U V) := by
  intro x y hxy
  rw [horizonScreenParameterCLM_read,horizonScreenParameterCLM_read] at hxy
  rcases h with ⟨_,hKU,hKV,hU,hV,hUV,hTK⟩
  have hUK := (hSym U K).trans hKU
  have hVK := (hSym V K).trans hKV
  have hVU := (hSym V U).trans hUV
  have h₁ := congrArg (B U) hxy
  simp only [map_add,map_smul,smul_eq_mul,hUK,hU,hUV,mul_zero,mul_one,zero_add,add_zero] at h₁
  have h₂ := congrArg (B V) hxy
  simp only [map_add,map_smul,smul_eq_mul,hVK,hVU,hV,mul_zero,mul_one,zero_add] at h₂
  rw [h₁,h₂] at hxy
  have hm : x 0 • K = y 0 • K := add_right_cancel (add_right_cancel hxy)
  have h₀ := congrArg (B T) hm
  simp only [map_smul,smul_eq_mul,hTK] at h₀
  have h₀' : x 0 = y 0 := by linarith only [h₀]
  ext i
  fin_cases i
  · exact h₀'
  · exact h₁
  · exact h₂

end
end EMClassification
#print axioms EMClassification.horizonScreenParameter_injective_of_gram

