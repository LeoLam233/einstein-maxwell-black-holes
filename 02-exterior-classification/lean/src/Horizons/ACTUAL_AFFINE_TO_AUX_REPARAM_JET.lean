import TOD6_HORIZON_ACTUAL_NORMALIZED_ARC_AFFINE_REPARAM_JET_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Changing the original affine ray to its genuine auxiliary
arclength clock gives the exact correction along that ray.
This is the reverse of the affine-time readback, not a separate
normalized null ODE imposed on the curve. -/
theorem horizon_actual_affine_to_auxiliary_reparametrization_jet
    (G : Cov2) (x v : ℝ → SpaceTimeModel) (a ρ : ℝ → ℝ) (t d : ℝ)
    (ha : 0 < a (ρ t))
    (hρ : HasDerivAt ρ (a (ρ t))⁻¹ t)
    (hA : HasDerivAt a d (ρ t))
    (hx : HasDerivAt x (v (ρ t)) (ρ t))
    (hv : HasDerivAt v (-chartGamma G (x (ρ t)) (v (ρ t)) (v (ρ t))) (ρ t)) :
    let X := x ∘ ρ
    let W := fun s => (a (ρ s))⁻¹ • v (ρ s)
    HasDerivAt X (W t) t ∧ HasDerivAt W
      ((-d / (a (ρ t))^2) • W t - chartGamma G (X t) (W t) (W t)) t := by
  dsimp only
  let b := a (ρ t)
  let w := v (ρ t)
  let Γ := chartGamma G (x (ρ t))
  refine ⟨hx.scomp t hρ,?_⟩
  have hD := hA.scomp t hρ
  have hV := hv.scomp t hρ
  have hI := hD.inv ha.ne'
  have hU := hI.smul hV
  convert hU using 1 <;> try rfl
  change (-d / b^2) • (b⁻¹ • w) - Γ (b⁻¹ • w) (b⁻¹ • w) =
    b⁻¹ • (b⁻¹ • (-Γ w w)) + (-(b⁻¹*d) / b^2) • w
  simp only [map_smul,smul_apply,smul_smul,smul_neg]
  rw [sub_eq_add_neg,add_comm]
  congr 1
  ring

end
end EMClassification
#print axioms EMClassification.horizon_actual_affine_to_auxiliary_reparametrization_jet
