import NULL_AREA_GRAPH_LOCAL_EXTENSION_R4
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Set Filter Function MeasureTheory
open scoped BigOperators
namespace EMClassification
noncomputable section

/-- The graph flux trace is integrable on a compact projected support.
The horizontal derivatives are the a.e. Lipschitz slopes, so the
graph need not be smooth and no extra integrability is assumed. -/
theorem nullArea_graphFlux_compact_integrable {A : Set SpaceModel} (hA : IsCompact A)
    (b ρ : SpaceModel → ℝ) (V : SpaceModel → ℝ × SpaceModel) {K : NNReal}
    (hLip : LipschitzWith K b) (hρ : Measurable ρ)
    (hVu : Measurable (fun y => (V y).1))
    (hVi : ∀ i : Fin 3, Measurable (fun y => (V y).2 i))
    {Cρ C : ℝ} (hCρ : 0 ≤ Cρ) (_hC : 0 ≤ C)
    (hbρ : ∀ y ∈ A, |ρ y| ≤ Cρ)
    (hbu : ∀ y ∈ A, |(V y).1| ≤ C)
    (hbi : ∀ y ∈ A, ∀ i : Fin 3, |(V y).2 i| ≤ C) :
    IntegrableOn (fun y => ρ y * ((V y).1 -
      ∑ i : Fin 3, fderiv ℝ b y (nullAreaWrittenAxis i) * (V y).2 i)) A := by
  let w := fun y => ρ y * ((V y).1 -
      ∑ i : Fin 3, fderiv ℝ b y (nullAreaWrittenAxis i) * (V y).2 i)
  have hw : Measurable w := hρ.mul (hVu.sub
    (Finset.measurable_sum _ fun i _ => (measurable_fderiv_apply_const ℝ b (nullAreaWrittenAxis i)).mul (hVi i)))
  let _ : IsFiniteMeasure (volume.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hA.measure_lt_top⟩
  apply Integrable.of_bound hw.aestronglyMeasurable
    (Cρ * (C + ∑ i : Fin 3, (K:ℝ) * ‖nullAreaWrittenAxis i‖ * C))
  filter_upwards [ae_restrict_mem hA.isClosed.measurableSet] with y hy
  let d := fun i : Fin 3 => fderiv ℝ b y (nullAreaWrittenAxis i)
  have hD (i : Fin 3) : ‖d i‖ ≤ (K:ℝ) * ‖nullAreaWrittenAxis i‖ :=
    ((fderiv ℝ b y).le_opNorm (nullAreaWrittenAxis i)).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz (𝕜:=ℝ) hLip) (norm_nonneg _))
  have hsum : ‖∑ i : Fin 3, d i * (V y).2 i‖ ≤
      ∑ i : Fin 3, (K:ℝ) * ‖nullAreaWrittenAxis i‖ * C := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul]
    exact mul_le_mul (hD i) (by simpa only [Real.norm_eq_abs] using hbi y hy i)
      (norm_nonneg _) (by positivity)
  change ‖ρ y * ((V y).1 - ∑ i : Fin 3, d i * (V y).2 i)‖ ≤ _
  rw [norm_mul]
  apply mul_le_mul (by simpa only [Real.norm_eq_abs] using hbρ y hy) _ (norm_nonneg _) hCρ
  exact (norm_sub_le _ _).trans (add_le_add (by simpa only [Real.norm_eq_abs] using hbu y hy) hsum)

end
end EMClassification
#print axioms EMClassification.nullArea_graphFlux_compact_integrable
