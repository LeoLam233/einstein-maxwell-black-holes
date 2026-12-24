import TOD6_OTHER_END_ACTUAL_LIP_LEFT_COORDINATE_TANGENT_GERM
import TOD6_OTHER_END_ACTUAL_LIP_TWO_CONORMAL_DERIVATIVES_EIGENLINES
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

/-- Read the two conormal derivatives of the same ambient field on
a genuine immersed lip path, with coefficients produced by the fixed
left coordinate of that lip. -/
theorem other_end_actual_same_lip_connection_in_two_conormal_kernels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Cov2) (j : E → SpaceTimeModel) (W : SpaceTimeModel → SpaceTimeModel)
    (P : SpaceTimeModel →L[ℝ] E) (c : ℝ → E) (t : ℝ) (u : E)
    (hc : HasDerivAt c u t)
    (hj : DifferentiableAt ℝ j (c t)) (hJ : DifferentiableAt ℝ (fderiv ℝ j) (c t))
    (hW : DifferentiableAt ℝ W (j (c t)))
    (hP : ∀ᶠ s in 𝓝 t, ∀ a : E, P (fderiv ℝ j (c s) a) = a)
    (hTang : ∀ᶠ s in 𝓝 t, W (j (c s)) ∈ (fderiv ℝ j (c s)).range)
    (ν μ : SpaceTimeModel →L[ℝ] ℝ)
    (hν : ∀ a : E, ν (fderiv ℝ j (c t) a) = 0)
    (hμ : ∀ a : E, μ (fderiv ℝ j (c t) a) = 0)
    (hνTG : ∀ a : E, ν (immersionSecond g j (c t) u a) = 0)
    (hμTG : ∀ a : E, μ (immersionSecond g j (c t) u a) = 0) :
    let A := fderiv ℝ W (j (c t)) (fderiv ℝ j (c t) u) +
      chartGamma g (j (c t)) (fderiv ℝ j (c t) u) (W (j (c t)))
    ν A = 0 ∧ μ A = 0 := by
  obtain ⟨hD,hRead⟩ := other_end_actual_fixed_lip_coordinate_reads_tangent_field_germ j W P c t u hc hj hW hP hTang
  exact ⟨other_end_actual_corner_curve_tangent_field_connection_for_any_written_lip
    g j W c _ t u _ hc hD hj hJ hW hRead ν hν (hνTG _),
    other_end_actual_corner_curve_tangent_field_connection_for_any_written_lip
    g j W c _ t u _ hc hD hj hJ hW hRead μ hμ (hμTG _)⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_same_lip_connection_in_two_conormal_kernels