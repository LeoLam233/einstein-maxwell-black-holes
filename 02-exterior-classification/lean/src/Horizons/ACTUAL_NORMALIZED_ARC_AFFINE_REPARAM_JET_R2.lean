import TOD6_HORIZON_GENERATOR_TRUE_AUXILIARY_NULL_SPEED_NORMALIZATION_R7

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Returning from the genuine auxiliary unit clock to affine
parameter on the same written null arc. The correction source
cancels exactly; there is no alternative geodesic or connection. -/
theorem horizon_actual_normalized_arc_affine_reparametrization_jet
    (G : Cov2) (A : SpaceTimeModel → ChartBilinear) (x v : ℝ → SpaceTimeModel)
    (a ψ : ℝ → ℝ) (t : ℝ)
    (ha : 0 < a (ψ t))
    (hψ : HasDerivAt ψ (a (ψ t))⁻¹ t)
    (hA : HasDerivAt a
      (horizonNullAuxiliarySpeedCorrection G A (x (ψ t)) (v (ψ t))*a (ψ t)) (ψ t))
    (hx : HasDerivAt x (v (ψ t)) (ψ t))
    (hv : HasDerivAt v (horizonNullAuxiliarySpeedCorrection G A (x (ψ t)) (v (ψ t)) • v (ψ t) -
      chartGamma G (x (ψ t)) (v (ψ t)) (v (ψ t))) (ψ t)) :
    let X := x ∘ ψ
    let U := fun s => (a (ψ s))⁻¹ • v (ψ s)
    HasDerivAt X (U t) t ∧ HasDerivAt U (-chartGamma G (X t) (U t) (U t)) t := by
  dsimp only
  let κ := horizonNullAuxiliarySpeedCorrection G A (x (ψ t)) (v (ψ t))
  let c := a (ψ t)
  let w := v (ψ t)
  let Γ := chartGamma G (x (ψ t))
  have hc : c ≠ 0 := ha.ne'
  refine ⟨hx.scomp t hψ,?_⟩
  have hV := hv.scomp t hψ
  have hC := hA.scomp t hψ
  have hI := hC.inv hc
  have hU := hI.smul hV
  convert hU using 1 <;> try rfl
  change -Γ (c⁻¹ • w) (c⁻¹ • w) =
    c⁻¹ • (c⁻¹ • (κ • w - Γ w w)) + (-((c⁻¹) * (κ*c)) / c^2) • w
  simp only [map_smul,smul_apply,smul_sub,smul_smul]
  have he : c⁻¹*(c⁻¹*κ) + -((c⁻¹) * (κ*c)) / c^2 = 0 := by field_simp; ring
  rw [sub_add_eq_add_sub,← add_smul,he,zero_smul,zero_sub]

end
end EMClassification
#print axioms EMClassification.horizon_actual_normalized_arc_affine_reparametrization_jet
