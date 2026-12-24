import TOD6_HORIZON_ACTUAL_CORNER_SELECTED_LABEL_AMBIENT_SIGNS_R10
import TOD2_ANY_END_KID_20_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- Pull any already selected pair of signed corner germs through the
same marked cut immersion, retaining the literal common side. -/
theorem actual_original_corner_marked_cut_pull_same_signed_pair
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x : SpaceModel) (hx : E.R₀ < ‖x‖) (side : Set M)
    (f g : SpaceTimeModel → ℝ) :
    let p := E.ι x
    let z := extChartAt STModel p p
    let j := (extChartAt STModel p) ∘ E.ι
    f z = 0 → g z = 0 → ContDiffAt ℝ ∞ f z → ContDiffAt ℝ ∞ g z →
    (∀ᶠ q in 𝓝 p, q ∈ side ↔ 0 < f (extChartAt STModel p q) ∧ 0 < g (extChartAt STModel p q)) →
    (f ∘ j) x = 0 ∧ (g ∘ j) x = 0 ∧ ContDiffAt ℝ ∞ (f ∘ j) x ∧
      ContDiffAt ℝ ∞ (g ∘ j) x ∧
      fderiv ℝ (f ∘ j) x = (fderiv ℝ f z).comp (fderiv ℝ j x) ∧
      fderiv ℝ (g ∘ j) x = (fderiv ℝ g z).comp (fderiv ℝ j x) ∧
      (∀ᶠ y in 𝓝 x, E.ι y ∈ side ↔ 0 < (f ∘ j) y ∧ 0 < (g ∘ j) y) := by
  intro p z j hf0 hg0 hf hg hSign
  have hι := E.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
  have he : ContMDiffAt STModel STModel ∞ (extChartAt STModel p) (E.ι x) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using
      (mem_extChartAt_source p : p ∈ (extChartAt STModel p).source))
  have hj : ContDiffAt ℝ ∞ j x := (he.comp x hι).contDiffAt
  have hf' : ContDiffAt ℝ ∞ f (j x) := hf
  have hg' : ContDiffAt ℝ ∞ g (j x) := hg
  have hD := hj.differentiableAt (by simp)
  exact ⟨hf0,hg0,hf'.comp x hj,hg'.comp x hj,
    ((hf'.differentiableAt (by simp)).hasFDerivAt.comp x hD.hasFDerivAt).fderiv,
    ((hg'.differentiableAt (by simp)).hasFDerivAt.comp x hD.hasFDerivAt).fderiv,
    hι.continuousAt.tendsto.eventually hSign⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_original_corner_marked_cut_pull_same_signed_pair