import TOD6_OTHER_END_ACTUAL_SELECTED_CORNER_PERSISTENT_SIDE_ROOM
import TOD6_OTHER_END_ACTUAL_SELECTED_LABEL_EXACT_SIGNED_FUNCTIONS_AND_PREDICATE
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

/-- Pair the *same* genuine persistent topological side with its two
exact signed ambient functions. This is what lets a nearby projected
root lift to the same original separated branch. -/
theorem ClassificationInput.other_end_actual_selected_corner_persistent_side_and_exact_signs
    (H : ClassificationInput (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hP : l.point ∈ H.HplusClosed) (hM : l.point ∈ H.HminusClosed) :
    let p := l.point
    let z := extChartAt STModel p p
    ∃ D : H.OriginalOneSideCornerJetBox p,
      FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
      ∃ W A : Set M, ∃ f g : SpaceTimeModel → ℝ,
        IsOpen W ∧ p ∈ W ∧ IsOpen A ∧ p ∈ closure A ∧ A ⊆ H.outside ∧ l.germ = 𝓝[A] p ∧
        (∀ q ∈ W, A ∈ originalExteriorSideLabels H.outside q) ∧
        (∀ᶠ q in 𝓝 p, q ∈ A ↔ D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel) <
          (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q ∈ H.outside) ∧
        (∀ u, f u = (D.frame.symm (u-z)).1-D.lowerSpatialContinuation (D.frame.symm (u-z)).2) ∧
        (∀ u, g u = D.upperSpatialContinuation (D.frame.symm (u-z)).2-(D.frame.symm (u-z)).1) ∧
        f z = 0 ∧ g z = 0 ∧ ContDiffAt ℝ ∞ f z ∧ ContDiffAt ℝ ∞ g z ∧
        fderiv ℝ f z = originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0) ∧
        fderiv ℝ g z = -originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0) ∧
        (∀ᶠ q in 𝓝 p, q ∈ A ↔ 0 < f (extChartAt STModel p q) ∧ 0 < g (extChartAt STModel p q)) := by
  intro p z
  obtain ⟨D,hD,W,A,hW,hp,hA,hSub,hCl,hLabel,hPers,hRead⟩ :=
    H.other_end_actual_selected_corner_has_persistent_original_side l hP hM
  obtain ⟨B,f,g,_,_,_,hOld,hF,hG,hf0,hg0,hf,hg,hDF,hDG,hSign⟩ :=
    D.actual_corner_same_original_ambient_signed_defining_germ_with_exact_functions
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ W := hW.mem_nhds hp
  have hPred := hNear.mono (fun q hq => hRead q hq)
  refine ⟨D,hD,W,A,f,g,hW,hp,hA,hCl,hSub,hLabel,hPers,hPred,hF,hG,hf0,hg0,hf,hg,hDF,hDG,?_⟩
  filter_upwards [hPred,hOld,hSign] with q h1 h2 h3
  exact h1.trans (h2.symm.trans h3)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_selected_corner_persistent_side_and_exact_signs
