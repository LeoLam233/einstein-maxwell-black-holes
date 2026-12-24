import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Eliminate the apparent supremum datum of the closed
Schauder estimate by paying the real local L² mass and a
small first-derivative price on a buffered ball. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped ENNReal
noncomputable section

theorem actualGraph_point_abs_from_same_buffer_L2
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : Set X) (Km : MeasurableSet K) (Kp : 0<μ K) (Kf : μ K<⊤)
    (u : X→ℝ) (x : X) (L : ℝ) (_L₀ : 0≤L)
    (m : IntegrableOn (fun y=>(u y)^2) K μ)
    (osc : ∀ y∈K,|u x-u y|≤L) :
    |u x|≤L+Real.sqrt ((∫ y in K,(u y)^2 ∂μ)/(μ K).toReal) := by
  have b₀ : 0<(μ K).toReal := ENNReal.toReal_pos Kp.ne' Kf.ne
  by_cases hb : |u x|≤L
  · exact hb.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  let C := |u x|-L
  have C₀ : 0<C := sub_pos.mpr (lt_of_not_ge hb)
  have pt (y : X) (hy : y∈K) : C^2≤(u y)^2 := by
    have T : |u x|≤|u x-u y|+|u y| := by
      calc
        _ = |(u x-u y)+u y| := congrArg abs (by ring)
        _ ≤ _ := abs_add_le _ _
    have B : C≤|u y| := by dsimp only [C]; linarith only [T,osc y hy]
    simpa only [sq_abs] using pow_le_pow_left₀ C₀.le B 2
  let ν := μ.restrict K
  let _ : IsFiniteMeasure ν := ⟨by
    change (μ.restrict K) Set.univ<⊤
    rw [Measure.restrict_apply_univ]
    exact Kf⟩
  have I : Integrable (fun _ : X=>C^2) ν := integrable_const _
  have C₂ : (μ K).toReal*C^2≤∫ y in K,(u y)^2 ∂μ := by
    have T := integral_mono_ae I m ((ae_restrict_mem Km).mono (fun y hy=>pt y hy))
    simpa only [ν,integral_const,MeasureTheory.measureReal_def,Measure.restrict_apply_univ,smul_eq_mul] using T
  have q : C^2≤(∫ y in K,(u y)^2 ∂μ)/(μ K).toReal :=
    (le_div_iff₀ b₀).mpr (by simpa only [mul_comm] using C₂)
  have H := Real.sqrt_le_sqrt q
  rw [Real.sqrt_sq C₀.le] at H
  dsimp only [C] at H
  linarith only [H]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_point_abs_from_same_buffer_L2
