import TOD4_DEGENERATE_END_ACTUAL_NH_SCREEN_CURVATURE_DIFFERENCE
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Compactly supported exact screen two-forms integrate
to zero in the actual two-dimensional chart. The finite
overlap argument can therefore use a localized connection
difference without adding a boundary at an atlas seam. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNH_written_screen_compact_partial_integrable
    (f : ActualNHScreenCoord→ℝ) (d : ContDiff ℝ 1 f) (k : HasCompactSupport f)
    (v : ActualNHScreenCoord) :
    Integrable (fun x=>fderiv ℝ f x v) := by
  exact ((d.fderiv_right (m:=0) (by simp)).clm_apply contDiff_const).continuous.integrable_of_hasCompactSupport
    (k.fderiv_apply ℝ v)

theorem actualNH_written_screen_compact_directional_integral_zero
    (p : ActualNHScreenCoord→ℝ) (s : ContDiff ℝ 1 p) (k : HasCompactSupport p) (v : ActualNHScreenCoord) :
    (∫ x,fderiv ℝ p x v)=0 := by
  let q := fun x=>fderiv ℝ p x v
  have iq : Integrable q := actualNH_written_screen_compact_partial_integrable p s k v
  have ip : Integrable p := s.continuous.integrable_of_hasCompactSupport k
  have J := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ:=(volume : Measure ActualNHScreenCoord)) (B:=ContinuousLinearMap.mul ℝ ℝ)
    (f:=fun _ : ActualNHScreenCoord=>(1:ℝ)) (f':=fun _=>0) (g:=p) (g':=q) (v:=v)
    (by simp) (by simpa using iq) (by simpa using ip)
    (fun x _=>(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).hasLineDerivAt v)
    (fun x _=>(s.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v)
  simpa using J

theorem actualNH_same_written_screen_exact_two_form_compact_Stokes
    (p : Fin 2→ActualNHScreenCoord→ℝ) (s : ∀ i,ContDiff ℝ 1 (p i)) (k : ∀ i,HasCompactSupport (p i)) :
    (∫ x,fderiv ℝ (p 1) x (actualNHScreenAxis 0)-
      fderiv ℝ (p 0) x (actualNHScreenAxis 1))=0 := by
  rw [integral_sub
    (actualNH_written_screen_compact_partial_integrable (p 1) (s 1) (k 1) _)
    (actualNH_written_screen_compact_partial_integrable (p 0) (s 0) (k 0) _),
    actualNH_written_screen_compact_directional_integral_zero (p 1) (s 1) (k 1),
    actualNH_written_screen_compact_directional_integral_zero (p 0) (s 0) (k 0),sub_zero]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_written_screen_compact_directional_integral_zero
#print axioms EMClassification.Tod4.actualNH_same_written_screen_exact_two_form_compact_Stokes
