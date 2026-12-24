import GEODESIC_ACTUAL_WRITTEN_ISOMETRY

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- Compose two actual local metric identifications before reading
the maximal graph. Each identification is of the complete original
germ; the composed one keeps the true derivative on the same event. -/
theorem c30rTod5_the_two_actual_written_isometries_compose_on_their_very_same_physical_spacetime_germ
    (A B C:Cov2)(F L:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)
    (f:WrittenIsometryAt A B F z)(g:WrittenIsometryAt B C L (F z)):
    WrittenIsometryAt A C (L∘F) z:=by
  refine ⟨g.smooth.comp z f.smooth,?_⟩
  have N:∀ᶠ y in 𝓝 (F z),DifferentiableAt ℝ L y:=
    ((g.smooth.of_le (by norm_num):ContDiffAt ℝ 1 L (F z)).eventually (by norm_num)).mono
      (fun _ h=>h.differentiableAt (by norm_num))
  have P:∀ᶠ y in 𝓝 z,DifferentiableAt ℝ F y:=
    ((f.smooth.of_le (by norm_num):ContDiffAt ℝ 1 F z).eventually (by norm_num)).mono
      (fun _ h=>h.differentiableAt (by norm_num))
  have T:Tendsto F (𝓝 z) (𝓝 (F z)):=f.smooth.continuousAt
  filter_upwards [T.eventually g.germ,f.germ,T.eventually N,P] with y hy hz yl yf
  intro u v
  change chartB C (L (F y)) (fderiv ℝ (L∘F) y u) (fderiv ℝ (L∘F) y v)=chartB A y u v
  rw [fderiv_comp y yl yf]
  exact (hy (fderiv ℝ F y u) (fderiv ℝ F y v)).trans (hz u v)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_two_actual_written_isometries_compose_on_their_very_same_physical_spacetime_germ
