import TOD6_OTHER_END_ACTUAL_AN_EXACT_WRITTEN_FIRST_DERIVATIVE_AND_THE_ACTUAL_TARGET_GERM_DETERMINE_THE_PHYSICAL_MANIFOLD_DERIVATIVE_WITHOUT_AN_EXTRA_SMOOTHNESS_PREMISE_R2
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_MOVING_EXPONENTIAL_HAS_THE_TRUE_WRITTEN_GERM_ZERO_LAUNCH_JET_AND_TWO_DERIVATIVES_AT_EACH_ADMITTED_PHASE
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Noncentral true screen derivatives. Only the screen source is
differentiated; no differentiable structure is used on any family
of base events or their choice of frames. -/
theorem ClassificationInput.other_end_actual_every_admitted_native_linear_screen_has_its_true_spatial_derivative_in_the_geodesic_flow
    (H:ClassificationInput (M:=M) (S:=S)) {Q:Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (b p:M) (D:Q→L[ℝ]SpaceTimeModel) (β:Q) (hb:b∈(extChartAt STModel p).source)
    {o:SpaceTimeModel} (A:ActualChartIVP (coordTensor H.g p) (extChartAt STModel p).target o)
    (hA:phaseIn p (b,D β)∈A.domain) :
    let F:=fun y:Q => H.actualExpBase (b,D y)
    MDifferentiableAt 𝓘(ℝ,Q) STModel F β ∧
      ∀ d:Q,chartForward p (F β) (mfderiv 𝓘(ℝ,Q) STModel F β d)=
        fderiv ℝ A.exp (phaseIn p (b,D β)) (0,chartForward p b (D d)) := by
  dsimp only
  let e:=extChartAt STModel p
  let m:=chartForward p b
  let B:=m.comp D
  let χ:=fun y:Q => (e b,B y)
  let Z:Q→L[ℝ]GeodesicState:=(0:Q→L[ℝ]SpaceTimeModel).prod B
  let F:=fun y:Q => H.actualExpBase (b,D y)
  have hχ : HasFDerivAt χ Z β := (hasFDerivAt_const (c:=e b) (x:=β)).prodMk B.hasFDerivAt
  have hE : ContDiffAt ℝ (1+1) A.exp (χ β) := (A.joint_regular hA).snd
  have hS := H.other_end_actual_native_exp_has_one_exact_written_germ_over_any_moving_admitted_physical_phase
    (fun _:Q => b) (fun y:Q => D y) β p hb continuousAt_const B.continuous.continuousAt A hA
  have hD : HasFDerivAt (e ∘ F) ((fderiv ℝ A.exp (χ β)).comp Z) β :=
    (((hE.differentiableAt (by norm_num)).hasFDerivAt.comp β hχ).congr_of_eventuallyEq (hS.mono (fun _ hs => hs.2)))
  obtain ⟨hMD,hTrue⟩ := other_end_actual_true_chart_target_germ_and_written_first_derivative_determine_the_physical_mfderivative
    F β p _ (hS.mono (fun _ hs => hs.1)) hD
  exact ⟨hMD,hTrue⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_every_admitted_native_linear_screen_has_its_true_spatial_derivative_in_the_geodesic_flow
