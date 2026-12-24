import TOD6_OTHER_END_ACTUAL_TANGENT_FIELD_CONNECTION_GENERAL_LIP
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

/-- Read a true tangent field by a fixed physical left coordinate map, rather
than postulating differentiability of a choice of tangent coefficients.
The readback holds even when the identity is only known as a path germ. -/
theorem other_end_actual_fixed_lip_coordinate_reads_tangent_field_germ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : E → SpaceTimeModel) (W : SpaceTimeModel → SpaceTimeModel)
    (P : SpaceTimeModel →L[ℝ] E) (c : ℝ → E) (t : ℝ) (u : E)
    (hc : HasDerivAt c u t)
    (hj : DifferentiableAt ℝ j (c t)) (hW : DifferentiableAt ℝ W (j (c t)))
    (hP : ∀ᶠ s in 𝓝 t, ∀ a : E, P (fderiv ℝ j (c s) a) = a)
    (hTang : ∀ᶠ s in 𝓝 t, W (j (c s)) ∈ (fderiv ℝ j (c s)).range) :
    HasDerivAt (fun s => P (W (j (c s))))
      (P (fderiv ℝ W (j (c t)) (fderiv ℝ j (c t) u))) t ∧
    (fun s => W (j (c s))) =ᶠ[𝓝 t]
      (fun s => fderiv ℝ j (c s) (P (W (j (c s))))) := by
  refine ⟨P.hasFDerivAt.comp_hasDerivAt t
    (hW.hasFDerivAt.comp_hasDerivAt t (hj.hasFDerivAt.comp_hasDerivAt t hc)), ?_⟩
  filter_upwards [hP, hTang] with s hs hw
  rcases hw with ⟨a, ha⟩
  change fderiv ℝ j (c s) a = W (j (c s)) at ha
  rw [← ha, hs]

end
end EMClassification
#print axioms EMClassification.other_end_actual_fixed_lip_coordinate_reads_tangent_field_germ