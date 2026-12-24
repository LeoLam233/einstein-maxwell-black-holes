import NULL_AREA_AFFINE_PARAMETER_FRAME_R3
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

/-- Return the tested affine ray integral to its real product
coordinates, with no extra Jacobian and with exact support. -/
theorem nullArea_affineParameter_signedIntegral (D : Set (ℝ × LabelPlane))
    (hD : MeasurableSet D) (w : ℝ × LabelPlane → ℝ) :
    (∫ x in rayParameterFrame.symm ⁻¹' D, w (rayParameterFrame.symm x)) =
      ∫ u in D, w u := by
  let e := rayParameterFrame.symm.toHomeomorph.toMeasurableEquiv
  have hE : MeasurePreserving e volume volume := rayParameterFrame_symm_measurePreserving
  have hpre : MeasurableSet (e ⁻¹' D) := hD.preimage e.measurable
  have he : (e ⁻¹' D).indicator (fun x => w (e x)) = D.indicator w ∘ e := by
    classical
    funext x
    change (e ⁻¹' D).indicator (fun x => w (e x)) x = D.indicator w (e x)
    rw [Set.indicator_apply,Set.indicator_apply]
    rfl
  change (∫ x in e ⁻¹' D, w (e x)) = ∫ u in D, w u
  rw [← integral_indicator hpre,he,← integral_indicator hD]
  exact hE.integral_comp' (D.indicator w)

end
end EMClassification
#print axioms EMClassification.nullArea_affineParameter_signedIntegral
