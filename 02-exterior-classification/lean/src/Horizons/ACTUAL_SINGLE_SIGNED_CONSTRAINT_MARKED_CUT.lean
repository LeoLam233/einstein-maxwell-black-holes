import TOD2_ANY_END_KID_20_R3
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Signed scalar pullback along the exact original marked cut chart.
Its differential is the original ambient conormal composed with the
actual marked cut legs in that same ambient chart. -/
theorem actual_original_marked_cut_pulls_single_signed_constraint
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x : SpaceModel) (hx : E.R₀ < ‖x‖)
    (D : Set M) (f : SpaceTimeModel → ℝ)
    (h0 : f (extChartAt STModel (E.ι x) (E.ι x)) = 0)
    (hF : ContDiffAt ℝ ∞ f (extChartAt STModel (E.ι x) (E.ι x)))
    (hSign : ∀ᶠ q in 𝓝 (E.ι x), q ∈ D ↔ 0 < f (extChartAt STModel (E.ι x) q)) :
    let j := fun y : SpaceModel => extChartAt STModel (E.ι x) (E.ι y)
    let F := f ∘ j
    F x = 0 ∧ ContDiffAt ℝ ∞ F x ∧
      fderiv ℝ F x = (fderiv ℝ f (j x)).comp (fderiv ℝ j x) ∧
      (∀ᶠ y in 𝓝 x, E.ι y ∈ D ↔ 0 < F y) := by
  intro j F
  have hι := E.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
  have he : ContMDiffAt STModel STModel ∞ (extChartAt STModel (E.ι x)) (E.ι x) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using
      (mem_extChartAt_source (E.ι x) : E.ι x ∈ (extChartAt STModel (E.ι x)).source))
  have hj : ContDiffAt ℝ ∞ j x := (he.comp x hι).contDiffAt
  have hF' : ContDiffAt ℝ ∞ f (j x) := hF
  exact ⟨h0,hF'.comp x hj,((hF'.differentiableAt (by simp)).hasFDerivAt.comp x
    (hj.differentiableAt (by simp)).hasFDerivAt).fderiv,hι.continuousAt.tendsto.eventually hSign⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_original_marked_cut_pulls_single_signed_constraint
