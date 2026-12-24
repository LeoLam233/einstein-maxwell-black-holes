import NULL_AREA_VERTICAL_FLUX
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Vertical contribution for a bounded continuous graph and a
genuine smooth weighted vertical component. Integrability below
the graph is inherited from the compactly supported derivative. -/
theorem nullArea_vertical_global {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [SFinite μ] {l : ℝ} {b : Y → ℝ}
    (hb : Continuous b) (hl : ∀ x, l ≤ b x)
    {W : Y × ℝ → ℝ} (hW : ContDiff ℝ 1 W)
    (h0 : ∀ x, W (x,l) = 0)
    (hD : Integrable (fun p => fderiv ℝ W p (0,1)) (μ.prod volume)) :
    (∫ p : Y × ℝ, (Ioo l (b p.1)).indicator (fun r => fderiv ℝ W (p.1,r) (0,1)) p.2
      ∂μ.prod volume) = ∫ x, W (x,b x) ∂μ := by
  let A : Set (Y × ℝ) := {p | l < p.2 ∧ p.2 < b p.1}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hb.measurable.comp measurable_fst))
  have he : (fun p : Y × ℝ => (Ioo l (b p.1)).indicator
      (fun r => fderiv ℝ W (p.1,r) (0,1)) p.2) =
      A.indicator (fun p => fderiv ℝ W p (0,1)) := by
    funext p
    rw [Set.indicator_apply,Set.indicator_apply]
    rfl
  refine nullFlux_vertical_box μ (l:=l) (b:=b) (W:=fun x t => W (x,t))
    (D:=fun x t => fderiv ℝ W (x,t) (0,1)) ?_ ?_
  · rw [he]
    exact hD.indicator hA
  · apply Filter.Eventually.of_forall
    intro x
    have hLine : ∀ t, HasDerivAt (fun r : ℝ => (x,r)) (0,1) t := by
      intro t
      exact (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
    have hC : Continuous (fun r : ℝ => fderiv ℝ W (x,r) (0,1)) :=
      ((hW.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)).clm_apply
        continuous_const
    exact ⟨hl x, fun t _ => (hW.differentiable (by norm_num) (x,t)).hasFDerivAt.comp_hasDerivAt t (hLine t),
      hC.intervalIntegrable l (b x),h0 x⟩

end
end EMClassification
#print axioms EMClassification.nullArea_vertical_global
