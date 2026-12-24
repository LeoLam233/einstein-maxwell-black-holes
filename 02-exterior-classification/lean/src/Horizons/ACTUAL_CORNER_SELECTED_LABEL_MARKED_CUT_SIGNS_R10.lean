import TOD6_HORIZON_ACTUAL_CORNER_SELECTED_LABEL_AMBIENT_SIGNS_R10
import TOD2_ANY_END_KID_20_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput

/-- On the actual marked initial cut, pull both smooth corner
inequalities back from the one original selected separated label.
Their derivatives are the same physical ambient conormals, evaluated
on the genuine written cut legs. -/
theorem actual_selected_corner_label_marked_cut_signed_defining_germ
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x : SpaceModel) (hx : E.R₀ < ‖x‖)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hl : l.point = E.ι x)
    (hP : l.point ∈ H.HplusClosed) (hM : l.point ∈ H.HminusClosed) :
    let p := l.point
    let j := fun y : SpaceModel => extChartAt STModel p (E.ι y)
    ∃ D : H.OriginalOneSideCornerJetBox p, ∃ side : Set M, ∃ f g : SpaceModel → ℝ,
      IsOpen side ∧ p ∈ closure side ∧ side ⊆ H.outside ∧ l.germ = 𝓝[side] p ∧
      f x = 0 ∧ g x = 0 ∧ ContDiffAt ℝ ∞ f x ∧ ContDiffAt ℝ ∞ g x ∧
      fderiv ℝ f x = (originalCornerAmbientConormal D.frame
        (fderiv ℝ D.lowerSpatialContinuation 0)).comp (fderiv ℝ j x) ∧
      fderiv ℝ g x = (-originalCornerAmbientConormal D.frame
        (fderiv ℝ D.upperSpatialContinuation 0)).comp (fderiv ℝ j x) ∧
      (∀ᶠ y in 𝓝 x, E.ι y ∈ side ↔ 0 < f y ∧ 0 < g y) := by
  intro p j
  obtain ⟨D,side,f,g,hS,hCl,hOut,hRead,hf0,hg0,hf,hg,hDf,hDg,hSign⟩ :=
    H.actual_selected_corner_label_has_same_signed_ambient_defining_germ l hP hM
  have hι := E.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
  have hp : E.ι x ∈ (extChartAt STModel p).source := hl ▸ mem_extChartAt_source p
  have he : ContMDiffAt STModel STModel ∞ (extChartAt STModel p) (E.ι x) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hp)
  have hj : ContDiffAt ℝ ∞ j x := (he.comp x hι).contDiffAt
  have hj0 : j x = extChartAt STModel p p := congrArg (extChartAt STModel p) hl.symm
  have hf' : ContDiffAt ℝ ∞ f (j x) := hj0.symm ▸ hf
  have hg' : ContDiffAt ℝ ∞ g (j x) := hj0.symm ▸ hg
  have hD := hj.differentiableAt (by simp)
  have hDf' : fderiv ℝ (f ∘ j) x = fderiv ℝ f (j x) ∘L fderiv ℝ j x :=
    ((hf'.differentiableAt (by simp)).hasFDerivAt.comp x hD.hasFDerivAt).fderiv
  have hDg' : fderiv ℝ (g ∘ j) x = fderiv ℝ g (j x) ∘L fderiv ℝ j x :=
    ((hg'.differentiableAt (by simp)).hasFDerivAt.comp x hD.hasFDerivAt).fderiv
  refine ⟨D,side,f ∘ j,g ∘ j,hS,hCl,hOut,hRead,?_,?_,hf'.comp x hj,hg'.comp x hj,?_,?_,?_⟩
  · simpa only [Function.comp_apply,hj0] using hf0
  · simpa only [Function.comp_apply,hj0] using hg0
  · rwa [hj0,hDf] at hDf'
  · rwa [hj0,hDg] at hDg'
  · have hT : Tendsto E.ι (𝓝 x) (𝓝 p) := by simpa only [p,←hl] using hι.continuousAt.tendsto
    exact hT.eventually hSign

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_selected_corner_label_marked_cut_signed_defining_germ
