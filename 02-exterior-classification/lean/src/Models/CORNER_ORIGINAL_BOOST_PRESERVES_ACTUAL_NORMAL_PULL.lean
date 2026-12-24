import TOD2_CORNER_ORIGINAL_NORMAL_ACTION_ACTUAL_EXP
import TOD4_ACTUAL_WRITTEN_PULLBACK_R2

/-! Actual metric pullback by the same physical normal exponential
chart; exact place where a genuine positive-period return supplies
the fixed diagonal boost used for whole-pattern Taylor parity. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actual_written_stationary_differentiable
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (t:ℝ) {x:SpaceTimeModel}
    (hx:x∈(extChartAt STModel p).target)
    (ht:H.flow.eval t ((extChartAt STModel p).symm x)∈(extChartAt STModel p).source) :
    DifferentiableAt ℝ (fun z=>chartWrittenFlow H.flow p (t,z)) x := by
  let e := extChartAt STModel p
  have he := mdifferentiableWithinAt_extChartAt_symm (I:=STModel) (x:=p) hx
  have hrange : Set.range STModel=Set.univ := by simp [STModel]
  rw [hrange,mdifferentiableWithinAt_univ] at he
  have hf : MDifferentiableAt STModel STModel (H.flow.eval t) (e.symm x) :=
    ((H.metric_stationary t).1.contMDiffAt).mdifferentiableAt (by simp)
  have ht' : H.flow.eval t (e.symm x)∈(chartAt SpaceTimeModel p).source := by
    simpa only [extChartAt_source,e] using ht
  have hp := mdifferentiableAt_extChartAt (I:=STModel) (x:=p) ht'
  exact (hp.comp x (hf.comp x he)).differentiableAt

def writtenCornerPullback {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G:Cov2) (C:E→SpaceTimeModel) (x u v:E) : ℝ :=
  chartB G (C x) (fderiv ℝ C x u) (fderiv ℝ C x v)

theorem ClassificationInput.actual_written_original_corner_metric_boost
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (t:ℝ)
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C:E→SpaceTimeModel) (A:E→L[ℝ]E) {x:E}
    (h₀:C x∈(extChartAt STModel p).target)
    (h₁:H.flow.eval t ((extChartAt STModel p).symm (C x))∈ (extChartAt STModel p).source)
    (D₀:DifferentiableAt ℝ C x) (D₁:DifferentiableAt ℝ C (A x))
    (enc:(fun z=>chartWrittenFlow H.flow p (t,C z))=ᶠ[𝓝 x](fun z=>C (A z))) :
    ∀ u v:E,writtenCornerPullback (coordTensor H.g p) C x u v =
      writtenCornerPullback (coordTensor H.g p) C (A x) (A u) (A v) := by
  let W := fun z=>chartWrittenFlow H.flow p (t,z)
  have D := H.actual_written_stationary_differentiable p t h₀ h₁
  have left := D.hasFDerivAt.comp x D₀.hasFDerivAt
  have right := D₁.hasFDerivAt.comp x A.hasFDerivAt
  have e := (left.congr_of_eventuallyEq enc.symm).unique right
  have names : W (C x)=C (A x) := enc.self_of_nhds
  intro u v
  have J (u:E) : fderiv ℝ W (C x) (fderiv ℝ C x u)=fderiv ℝ C (A x) (A u) :=
    congrArg (fun B:E→L[ℝ]SpaceTimeModel=>B u) e
  have T := actualWrittenTensor_pullback H.flow H.g H.metric_stationary p t
    (C x) (fderiv ℝ C x u) (fderiv ℝ C x v) h₀ h₁
  change chartB (coordTensor H.g p) (W (C x))
      (fderiv ℝ W (C x) (fderiv ℝ C x u))
      (fderiv ℝ W (C x) (fderiv ℝ C x v)) =
    chartB (coordTensor H.g p) (C x) (fderiv ℝ C x u) (fderiv ℝ C x v) at T
  rw [names,J,J] at T
  exact T.symm

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_written_stationary_differentiable
#print axioms EMClassification.ClassificationInput.actual_written_original_corner_metric_boost
