import GEODESIC_ACTUAL_WRITTEN_ISOMETRY

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- A literal local inverse of the true physical chart change carries
exactly the original written isometry. This is a full-germ statement
rather than an identification of two central metric matrices. -/
theorem c30rTod5_the_true_local_inverse_of_a_physical_written_isometry_carries_its_entire_original_metric_germ
    (B G:Cov2)(F I:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)
    (ff:WrittenIsometryAt B G F z)(iv:ContDiffAt ℝ (1+1) I (F z))
    (iz:I (F z)=z)(comp:F∘I=ᶠ[𝓝 (F z)] id):
    WrittenIsometryAt G B I (F z):=by
  refine ⟨iv,?_⟩
  have near : Tendsto I (𝓝 (F z)) (𝓝 z) := by
    have h : Tendsto I (𝓝 (F z)) (𝓝 (I (F z))) := iv.continuousAt
    rwa [iz] at h
  have D : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ F x :=
    ((ff.smooth.of_le (by norm_num) : ContDiffAt ℝ 1 F z).eventually (by norm_num)).mono
      (fun _ h=>h.differentiableAt (by norm_num))
  have E : ∀ᶠ x in 𝓝 (F z), DifferentiableAt ℝ I x :=
    ((iv.of_le (by norm_num) : ContDiffAt ℝ 1 I (F z)).eventually (by norm_num)).mono
      (fun _ h=>h.differentiableAt (by norm_num))
  filter_upwards [near.eventually ff.germ,near.eventually D,E,comp.eventuallyEq_nhds] with x px fx ix cx
  intro u v
  have d : fderiv ℝ (F ∘ I) x = fderiv ℝ (id : SpaceTimeModel→SpaceTimeModel) x :=
    cx.fderiv_eq
  rw [fderiv_comp x fx ix, fderiv_id] at d
  have actual (u:SpaceTimeModel) :
      fderiv ℝ F (I x) (fderiv ℝ I x u)=u :=
    congrArg (fun D:SpaceTimeModel→L[ℝ]SpaceTimeModel=>D u) d
  change chartB B (I x) (fderiv ℝ I x u) (fderiv ℝ I x v)=chartB G x u v
  rw [←px (fderiv ℝ I x u) (fderiv ℝ I x v)]
  change chartB G (F (I x)) (fderiv ℝ F (I x) (fderiv ℝ I x u))
    (fderiv ℝ F (I x) (fderiv ℝ I x v))=chartB G x u v
  rw [actual u,actual v,show F (I x)=x from cx.eq_of_nhds]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_local_inverse_of_a_physical_written_isometry_carries_its_entire_original_metric_germ
