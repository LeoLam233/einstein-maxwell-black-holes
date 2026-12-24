import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Read a single first derivative in either direction. One local
target germ suffices; no differentiability of the whole parameter
family on a neighborhood is required. -/
theorem other_end_actual_true_chart_target_germ_and_written_first_derivative_determine_the_physical_mfderivative
    {Q:Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (f:Q→M) (x:Q) (p:M) (B:Q→L[ℝ]SpaceTimeModel)
    (hSrc:∀ᶠ y in 𝓝 x,f y∈(extChartAt STModel p).source)
    (hD:HasFDerivAt ((extChartAt STModel p) ∘ f) B x) :
    MDifferentiableAt 𝓘(ℝ,Q) STModel f x ∧
      ∀ v:Q,chartForward p (f x) (mfderiv 𝓘(ℝ,Q) STModel f x v)=B v := by
  let e:=extChartAt STModel p
  have hp : f x∈e.source := hSrc.self_of_nhds
  have hInv : ContMDiffAt STModel STModel 1 e.symm (e (f x)) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source hp))
  have hf' : MDifferentiableAt 𝓘(ℝ,Q) STModel (e ∘ f) x := mdifferentiableAt_iff_differentiableAt.mpr hD.differentiableAt
  have hf : MDifferentiableAt 𝓘(ℝ,Q) STModel f x := by
    apply ((hInv.mdifferentiableAt (by decide)).comp x hf').congr_of_eventuallyEq
    exact hSrc.mono (fun y hy => (e.left_inv hy).symm)
  refine ⟨hf,?_⟩
  intro v
  have he : MDifferentiableAt STModel STModel e (f x) := mdifferentiableAt_extChartAt
    (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using hp)
  have hRead : fderiv ℝ (e ∘ f) x v=chartForward p (f x) (mfderiv 𝓘(ℝ,Q) STModel f x v) := by
    rw [←mfderiv_eq_fderiv,mfderiv_comp x he hf]
    rfl
  rw [hD.fderiv] at hRead
  exact hRead.symm

end
end EMClassification
#print axioms EMClassification.other_end_actual_true_chart_target_germ_and_written_first_derivative_determine_the_physical_mfderivative
