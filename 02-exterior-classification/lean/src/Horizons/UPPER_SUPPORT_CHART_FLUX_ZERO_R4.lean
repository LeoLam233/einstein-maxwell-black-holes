import TOD6_HORIZON_UPPER_SUPPORT_PRODUCT_ZERO_FLUX
import NULL_AREA_AREA_FORMULA_R3
import NULL_AREA_AFFINE_PARAMETER_INTEGRAL_R4

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- The physical graph flux integral transforms through the same
actual spatial projection that represents the upper support.
Pointwise screen/derivative readout plus the endpoint cutoff imply
zero after area change and Fubini, with the sign already in w. -/
theorem horizon_upper_support_chart_flux_zero
    (F : SpaceModel → SpaceModel) (D : SpaceModel → SpaceModel →L[ℝ] SpaceModel)
    (flux : SpaceModel → ℝ)
    (B : Set LabelPlane) (hB : MeasurableSet B)
    (w : LabelPlane → ℝ) (ψ Dψ : ℝ → LabelPlane → ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (hD : ∀ y k, k ∈ uIcc a b → HasDerivAt (fun s => ψ s y) (Dψ k y) k)
    (hInt : ∀ y, IntervalIntegrable (fun k => Dψ k y) volume a b)
    (hEnd : ∀ y, ψ a y = 0 ∧ ψ b y = 0)
    (hF : Integrable (fun p : ℝ × LabelPlane => w p.2 * Dψ p.1 p.2)
      (((volume : Measure ℝ).restrict (Ioc a b)).prod ((volume : Measure LabelPlane).restrict B))) :
    let Q := Ioc a b ×ˢ B
    let S := rayParameterFrame.symm ⁻¹' Q
    (∀ x ∈ S, HasFDerivWithinAt F (D x) S x) →
    InjOn F S →
    (∀ x ∈ S, |(D x).det| * flux (F x) =
      w (rayParameterFrame.symm x).2 * Dψ (rayParameterFrame.symm x).1 (rayParameterFrame.symm x).2) →
    (∫ x in F '' S, flux x) = 0 := by
  dsimp only
  intro hF' hI hRead
  let Q := Ioc a b ×ˢ B
  let S := rayParameterFrame.symm ⁻¹' Q
  let W := fun p : ℝ × LabelPlane => w p.2 * Dψ p.1 p.2
  have hQ : MeasurableSet Q := measurableSet_Ioc.prod hB
  have hS : MeasurableSet S := hQ.preimage rayParameterFrame.symm.continuous.measurable
  have hEq : (fun x => |(D x).det| * flux (F x)) =ᵐ[(volume : Measure SpaceModel).restrict S]
      (W ∘ rayParameterFrame.symm) :=
    (ae_restrict_iff' hS).2 (Eventually.of_forall hRead)
  calc
    (∫ x in F '' S, flux x) = ∫ x in S, |(D x).det| * flux (F x) :=
      (rayFlux_chart_area_change volume hS hF' hI flux).2
    _ = ∫ x in S, W (rayParameterFrame.symm x) := integral_congr_ae hEq
    _ = ∫ p in Q, W p := nullArea_affineParameter_signedIntegral Q hQ W
    _ = 0 := by
      change (∫ p, W p ∂(((volume : Measure ℝ).prod (volume : Measure LabelPlane)).restrict
        (Ioc a b ×ˢ B))) = 0
      rw [← Measure.prod_restrict,integral_prod_symm _ hF]
      simp_rw [integral_const_mul,← intervalIntegral.integral_of_le hab]
      exact horizon_upper_support_zero_area_flux ((volume : Measure LabelPlane).restrict B) w ψ Dψ
        a b hD hInt hEnd

end
end EMClassification
#print axioms EMClassification.horizon_upper_support_chart_flux_zero
