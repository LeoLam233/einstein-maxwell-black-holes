import integration_tod3.RestActualPhysicalGraphNativeMetricPositive
namespace EMClassification.Tod3.Recovery
open Set Filter Function StationaryRicci ChartCovariance Tod4 RestHarmonic SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
variable {M Y:Type*} [TopologicalSpace M] [TopologicalSpace Y] [ChartedSpace SpaceTimeModel M]

theorem kn_actual_the_chart_Gram_of_an_arbitrary_actual_spacelike_section_is_its_true_ambient_quadratic_form_on_every_nonzero_spatial_vector
    (s:SpaceModel→M) (B:MetricField M) (x:SpaceModel)
    (pos:∀v:SpaceModel,v≠0→0<B (s x) (mfderiv NativeSpaceModel STModel s x v) (mfderiv NativeSpaceModel STModel s x v))
    (v:Tangent) (hv:v≠0):0<spinPhysicalQuadratic (restMassActualNativeSpatialSectionPull s B x) v:=by
  let G := restMassActualNativeSpatialSectionPull s B x
  let J : SpaceModel→L[ℝ]TVec (s x) := mfderiv NativeSpaceModel STModel s x
  let w : SpaceModel := WithLp.toLp 2 v
  have w0 : w≠0 := fun h=>hv (funext (fun i=>congrArg (fun y : SpaceModel=>y i) h))
  let S₀ : Ix3→TVec (s x) := fun i=>v i • J (endUnitAxis i)
  have Ju : J w=∑ i : Ix3,S₀ i := by
    calc
      _=J (∑ i : Ix3,v i • endUnitAxis i) := congrArg J (sum_smul_endUnitAxis w).symm
      _=_ := by simp only [S₀,map_sum,map_smul]
  have E : B (s x) (J w) (J w)=spinPhysicalQuadratic G v := by
    unfold spinPhysicalQuadratic
    have L := map_sum (B (s x)) S₀ Finset.univ
    have M := congrArg (fun F : TVec (s x)→L[ℝ]ℝ=>F (∑ i : Ix3,S₀ i)) L
    rw [_root_.sum_apply] at M
    rw [Ju,M]
    apply Finset.sum_congr rfl
    intro i _
    change B (s x) (v i • J (endUnitAxis i)) (∑ j,S₀ j)=_
    rw [map_smul,_root_.smul_apply,map_sum,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change v i*(B (s x) (J (endUnitAxis i)) (v j • J (endUnitAxis j)))=_
    rw [map_smul,smul_eq_mul]
    change v i*(v j*(B (s x) (J (endUnitAxis i)) (J (endUnitAxis j))))=
      B (s x) (J (endUnitAxis i)) (J (endUnitAxis j))*v i*v j
    ring
  exact E ▸ pos w w0


variable [ChartedSpace SpaceModel Y]

theorem kn_actual_the_native_metric_of_the_actual_immersed_spacelike_section_is_positive_everywhere_in_each_of_its_real_orbit_charts_without_assuming_a_separate_coordinate_positivity
    (s:Y→M) (B:MetricField M) (p:OpenPartialHomeomorph Y SpaceModel) (x:SpaceModel) (hx:x∈p.target)
    (sC:ContMDiff CutModel STModel ∞ s) (D:ContMDiffOn CutModel NativeSpaceModel ∞ p p.source)
    (I:ContMDiffOn NativeSpaceModel CutModel ∞ p.symm p.target)
    (spacelike:∀q:Y,∀u:TangentSpace CutModel q,u≠0→0<B (s q) (mfderiv CutModel STModel s q u) (mfderiv CutModel STModel s q u)):
    ∀v:Tangent,v≠0→0<spinPhysicalQuadratic (restMassActualNativeSpatialSectionPull (s∘p.symm) B x) v:=by
  have inj:=rest_mass_actual_native_coordinate_inverse_tangent_injective p x hx D I
  have i:=((I x hx).contMDiffAt (p.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have d:=(sC.contMDiffAt (x:=p.symm x)).mdifferentiableAt (by simp)
  apply kn_actual_the_chart_Gram_of_an_arbitrary_actual_spacelike_section_is_its_true_ambient_quadratic_form_on_every_nonzero_spatial_vector
  intro u hu
  have nu:mfderiv NativeSpaceModel CutModel p.symm x u≠0:=by
    intro a
    exact hu (inj (a.trans ((mfderiv NativeSpaceModel CutModel p.symm x).map_zero).symm))
  rw [mfderiv_comp x d i]
  exact spacelike _ _ nu
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_chart_Gram_of_an_arbitrary_actual_spacelike_section_is_its_true_ambient_quadratic_form_on_every_nonzero_spatial_vector
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_native_metric_of_the_actual_immersed_spacelike_section_is_positive_everywhere_in_each_of_its_real_orbit_charts_without_assuming_a_separate_coordinate_positivity
