import TOD6_OTHER_END_ACTUAL_SAME_LIP_CONNECTION_TWO_KERNELS

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

/-- The exact original written connection preserves the two lip kernels in
every same immersed tangent direction. Affine label paths cost no additional
physical choices; the only tangent field is the actual field W. -/
theorem other_end_actual_same_lip_all_tangent_connection_in_two_kernels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Cov2) (j : E → SpaceTimeModel) (W : SpaceTimeModel → SpaceTimeModel)
    (P : SpaceTimeModel →L[ℝ] E) (y : E)
    (hj : DifferentiableAt ℝ j y) (hJ : DifferentiableAt ℝ (fderiv ℝ j) y)
    (hW : DifferentiableAt ℝ W (j y))
    (hP : ∀ᶠ z in 𝓝 y, ∀ a : E, P (fderiv ℝ j z a) = a)
    (hTang : ∀ᶠ z in 𝓝 y, W (j z) ∈ (fderiv ℝ j z).range)
    (ν μ : SpaceTimeModel →L[ℝ] ℝ)
    (hν : ∀ a : E, ν (fderiv ℝ j y a) = 0)
    (hμ : ∀ a : E, μ (fderiv ℝ j y a) = 0)
    (hνTG : ∀ u a : E, ν (immersionSecond g j y u a) = 0)
    (hμTG : ∀ u a : E, μ (immersionSecond g j y u a) = 0) :
    ∀ u : E,
      let A := fderiv ℝ W (j y) (fderiv ℝ j y u) +
        chartGamma g (j y) (fderiv ℝ j y u) (W (j y))
      ν A = 0 ∧ μ A = 0 := by
  intro u
  let c : ℝ → E := fun t => y+t • u
  have hc₀ : c 0 = y := by simp [c]
  have hc : HasDerivAt c u 0 := by
    simpa only [c,id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const u).const_add y)
  have Hc : Tendsto c (𝓝 0) (𝓝 y) := hc₀ ▸ hc.continuousAt
  have hcP := Hc.eventually hP
  have hcTang := Hc.eventually hTang
  have hBoth := other_end_actual_same_lip_connection_in_two_conormal_kernels
    g j W P c 0 u hc (hc₀.symm ▸ hj) (hc₀.symm ▸ hJ)
    (hc₀.symm ▸ hW) hcP hcTang ν μ (hc₀.symm ▸ hν) (hc₀.symm ▸ hμ)
    (hc₀.symm ▸ hνTG u) (hc₀.symm ▸ hμTG u)
  simpa only [hc₀] using hBoth

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_lip_all_tangent_connection_in_two_kernels