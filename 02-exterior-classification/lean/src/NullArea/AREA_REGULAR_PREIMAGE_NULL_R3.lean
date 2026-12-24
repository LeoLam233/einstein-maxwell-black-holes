import NULL_AREA_AREA_FORMULA_R3
import Mathlib.MeasureTheory.Measure.WithDensity

open Set Filter Function MeasureTheory
namespace EMClassification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A base null exception pulls back to a null set on a genuinely
regular, injective projected ray branch. Thus graph slopes equal
almost everywhere remain equal after the physical ray inverse chart. -/
theorem nullArea_regular_preimage_null {D : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (hDer : ∀ x ∈ D, HasFDerivWithinAt f (f' x) D x)
    (hInj : InjOn f D) (hReg : ∀ x ∈ D, (f' x).det ≠ 0)
    {N : Set E} (hn : μ N = 0) (hC₀ : MeasurableSet (D ∩ f ⁻¹' N)) :
    μ (D ∩ f ⁻¹' N) = 0 := by
  let C := D ∩ f ⁻¹' N
  have hC : MeasurableSet C := hC₀
  have hSub : C ⊆ D := inter_subset_left
  have h' (x : E) (hx : x ∈ C) : HasFDerivWithinAt f (f' x) C x :=
    (hDer x (hSub hx)).mono hSub
  have hIm : μ (f '' C) = 0 := measure_mono_null (fun _ ⟨x,hx,he⟩ => he ▸ hx.2) hn
  have hI := lintegral_abs_det_fderiv_eq_addHaar_image μ hC h' (hInj.mono hSub)
  rw [hIm] at hI
  have hDet : AEMeasurable (fun x => ENNReal.ofReal |(f' x).det|) (μ.restrict C) :=
    aemeasurable_ofReal_abs_det_fderivWithin μ hC h'
  have hz := (lintegral_eq_zero_iff' hDet).mp hI
  have hfalse : ∀ᵐ x ∂μ.restrict C, False := by
    filter_upwards [ae_restrict_mem hC,hz] with x hx he
    exact (hReg x (hSub hx)) (abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp he) (abs_nonneg _)))
  rw [ae_iff] at hfalse
  simpa only [not_false_eq_true,Set.ofPred_true,Measure.restrict_apply_univ] using hfalse

end EMClassification
#print axioms EMClassification.nullArea_regular_preimage_null
