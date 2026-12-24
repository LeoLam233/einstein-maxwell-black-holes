import TOD6_OTHER_END_ACTUAL_ORDINARY_LABEL_ORIGINAL_VISIBILITY_R2
import TOD6_HORIZON_ACTUAL_SINGLE_SIGNED_CONSTRAINT_MARKED_CUT

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Both visible ordinary branches produce a signed scalar on the
original marked cut. The center differential is kept exactly. -/
theorem ClassificationInput.other_end_actual_ordinary_same_marked_cut_signed_germ
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x : SpaceModel) (hx : E.R₀ < ‖x‖)
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hE : l.point = E.ι x)
    (hSide : (l.point ∈ H.HplusClosed ∧ l.point ∉ H.HminusClosed) ∨
      (l.point ∈ H.HminusClosed ∧ l.point ∉ H.HplusClosed)) :
    let p := E.ι x
    let z := extChartAt STModel p p
    let j := (extChartAt STModel p) ∘ E.ι
    ∃ f : SpaceTimeModel → ℝ, ∃ F : SpaceModel → ℝ,
      F = f ∘ j ∧ F x = 0 ∧ ContDiffAt ℝ ∞ F x ∧
      fderiv ℝ F x = (fderiv ℝ f z).comp (fderiv ℝ j x) ∧
      (∀ᶠ y in 𝓝 x, E.ι y ∈ H.outside ↔ 0 < F y) := by
  intro p z j
  obtain ⟨hFuture,hPast⟩ := H.other_end_actual_ordinary_label_has_original_visibility l
  have hAmb : ∃ f : SpaceTimeModel → ℝ,
      f z = 0 ∧ ContDiffAt ℝ ∞ f z ∧
      (∀ᶠ q in 𝓝 p, q ∈ H.outside ↔ 0 < f (extChartAt STModel p q)) := by
    rcases hSide with ⟨hP,hnM⟩ | ⟨hM,hnP⟩
    · have hP' : p ∈ H.HplusClosed := Eq.mp (congrArg (fun q : M => q ∈ H.HplusClosed) hE) hP
      have hf' : p ∈ chronoFuture H.g H.timeDirection H.saturatedEnd := Eq.mp (congrArg (fun q : M => q ∈ chronoFuture H.g H.timeDirection H.saturatedEnd) hE) (hFuture hnM)
      obtain ⟨V,_,_,D,hD⟩ := H.original_future_horizon_smooth_physical_rigidity hP' hf'
      obtain ⟨f,hf,hc,_,hsg⟩ := D.actual_ordinary_own_smooth_horizon_signed_boundary hD
      exact ⟨f,hf,hc,hsg⟩
    · have hM' : p ∈ H.HminusClosed := Eq.mp (congrArg (fun q : M => q ∈ H.HminusClosed) hE) hM
      have hp' : p ∈ chronoPast H.g H.timeDirection H.saturatedEnd := Eq.mp (congrArg (fun q : M => q ∈ chronoPast H.g H.timeDirection H.saturatedEnd) hE) (hPast hnP)
      obtain ⟨_,_,_,_,_,f,hf,hc,_,hsg⟩ :=
        H.original_visible_past_ordinary_signed_constraint_on_its_own_box hM' hp'
      exact ⟨f,hf,hc,hsg⟩
  obtain ⟨f,hf,hc,hs⟩ := hAmb
  obtain ⟨h0,hF,hD,hS⟩ := H.actual_original_marked_cut_pulls_single_signed_constraint E x hx H.outside f hf hc hs
  exact ⟨f,f ∘ j,rfl,h0,hF,hD,hS⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_ordinary_same_marked_cut_signed_germ