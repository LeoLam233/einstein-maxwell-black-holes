import NULL_AREA_GRAPH_DERIV_AE_R4
import Mathlib.MeasureTheory.Measure.Prod

open Set Filter MeasureTheory
open scoped Topology
namespace EMClassification

/-- Equality on the graph coincidence set passes to the real line
derivatives in one chosen coordinate by Fubini. This is the measure
bridge used separately for each horizontal coordinate of the box. -/
theorem graph_fiber_deriv_ae_eq
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    {S : Set (Y × ℝ)} (hS : MeasurableSet S)
    {f g : Y → ℝ → ℝ} {df dg : Y × ℝ → ℝ} (hdf : Measurable df) (hdg : Measurable dg)
    (he : ∀ p ∈ S, f p.1 p.2 = g p.1 p.2)
    (hf : ∀ᵐ y ∂μ, ∀ᵐ x ∂volume.restrict ((Prod.mk y) ⁻¹' S), HasDerivAt (f y) (df (y,x)) x)
    (hg : ∀ᵐ y ∂μ, ∀ᵐ x ∂volume.restrict ((Prod.mk y) ⁻¹' S), HasDerivAt (g y) (dg (y,x)) x) :
    df =ᵐ[(μ.prod volume).restrict S] dg := by
  have hm : MeasurableSet {p | p ∈ S → df p = dg p} := by
    simp only [imp_iff_not_or]
    exact hS.compl.union (measurableSet_eq_fun hdf hdg)
  apply (ae_restrict_iff' hS).2
  apply (Measure.ae_prod_iff_ae_ae hm).2
  filter_upwards [hf,hg] with y hyf hyg
  have hy : MeasurableSet ((Prod.mk y) ⁻¹' S) :=
    hS.preimage (measurable_const.prodMk measurable_id)
  apply (ae_restrict_iff' hy).1
  have hEq := graph_line_deriv_ae_eq hy (fun x hx => he (y,x) hx)
    (hyf.mono fun _ h => h.differentiableAt) (hyg.mono fun _ h => h.differentiableAt)
  filter_upwards [hyf,hyg,hEq] with x hxF hxG hEqx
  exact hxF.deriv.symm.trans (hEqx.trans hxG.deriv)

end EMClassification

#print axioms EMClassification.graph_fiber_deriv_ae_eq
