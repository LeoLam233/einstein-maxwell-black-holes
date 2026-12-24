import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_PROJECTION_SURJECTIVE_TWO_FIBER
import TOD4_TOD5_S1_ACTUAL_TWO_TRUE_ORIGINAL_SIGNED_CORNER_CONSTRAINTS_ARE_SMOOTH_THROUGHOUT_ONE_SHARED_PHYSICAL_ROOM
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_TWO_QUADRANTS_EXACT_BRANCH_GERMS_R2
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_ONE_QUADRANT_EXACT_BRANCH_GERM_R2
import TOD6_HORIZON_ACTUAL_CORNER_SHARED_JET_BOXES_KEEP_FUTURE_COLUMN
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput

/-- Choose the two genuine signed smooth constraints of the supplied
original separated label, even when the ambient corner has two
local exterior components with the same physical basepoint. -/
theorem actualS1_selected_corner_label_owns_both_smooth_physical_constraints_on_the_same_open_room
    (H : ClassificationInput (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hP : l.point ∈ H.HplusClosed) (hM : l.point ∈ H.HminusClosed) :
    let p := l.point
    let z := extChartAt STModel p p
    ∃ D : H.OriginalOneSideCornerJetBox p,
      FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
      ∃ side : Set M, ∃ f g : SpaceTimeModel → ℝ,
      IsOpen side ∧ p ∈ closure side ∧ side ⊆ H.outside ∧ l.germ = 𝓝[side] p ∧
      f z = 0 ∧ g z = 0 ∧ ContDiffAt ℝ ∞ f z ∧ ContDiffAt ℝ ∞ g z ∧
      (∀ᶠ w in 𝓝 z,ContDiffAt ℝ ∞ f w ∧ ContDiffAt ℝ ∞ g w) ∧
      fderiv ℝ f z = originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0) ∧
      fderiv ℝ g z = -originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0) ∧
      (∀ᶠ q in 𝓝 p, q ∈ side ↔
        0 < f (extChartAt STModel p q) ∧ 0 < g (extChartAt STModel p q)) := by
  intro p z
  have hCl := original_actual_side_germ_base_point_in_exterior_closure H.outside l
  have build (D : H.OriginalOneSideCornerJetBox p)
      (hFuture : FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))))
      (A : Set M) (hG : l.germ = 𝓝[A] p)
      (hA : ∀ᶠ q in 𝓝 p, q ∈ A ↔
        D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel) <
          (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q ∈ H.outside) :
      ∃ D : H.OriginalOneSideCornerJetBox p,
        FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
        ∃ side : Set M, ∃ f g : SpaceTimeModel → ℝ,
        IsOpen side ∧ p ∈ closure side ∧ side ⊆ H.outside ∧ l.germ = 𝓝[side] p ∧
        f z = 0 ∧ g z = 0 ∧ ContDiffAt ℝ ∞ f z ∧ ContDiffAt ℝ ∞ g z ∧
        (∀ᶠ w in 𝓝 z,ContDiffAt ℝ ∞ f w ∧ ContDiffAt ℝ ∞ g w) ∧
      fderiv ℝ f z = originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0) ∧
        fderiv ℝ g z = -originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0) ∧
        (∀ᶠ q in 𝓝 p, q ∈ side ↔
          0 < f (extChartAt STModel p q) ∧ 0 < g (extChartAt STModel p q)) := by
    obtain ⟨side,f,g,hOpen,hS,hSub,hLabel,h0,h1,hf,hg,hFS,hF,hG',hSign⟩ :=
      D.actualS1_same_original_ambient_signed_defining_germ_keeps_an_entire_shared_smooth_room
    have he : 𝓝[A] p = 𝓝[side] p := by
      apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
      filter_upwards [hA,hLabel] with q h1 h2
      exact propext (h1.trans h2.symm)
    exact ⟨D,hFuture,side,f,g,hOpen,hS,hSub,hG.trans he,h0,h1,hf,hg,hFS,hF,hG',hSign⟩
  obtain ⟨B,hFuture,U,hFU,hPU,hQU,hn,ho|⟨D,hFD,hPD,hQD,he⟩⟩ :=
    H.original_corner_shared_actual_jet_boxes_keep_same_future_column hP hM hCl
  · have hFutureU : FutureTimelike H.g H.timeDirection p (chartBackward p p (U.frame (1,0))) := by rwa [hFU]
    have hpos : ∀ᶠ x in 𝓝 (0:SpaceModel), 0 < (U.bPlus-U.bMinus) x →
        0 < fderiv ℝ (U.bPlus-U.bMinus) x U.axis := by
      filter_upwards [ho,ball_mem_nhds (0:SpaceModel) B.R_pos] with x hx hxB hgap
      rw [hPU,hQU] at hgap ⊢
      exact hx hxB hgap
    obtain ⟨C,hC,hRead⟩ := U.original_corner_one_actual_quadrant_makes_exact_branch_germ hpos
    rcases original_local_exterior_any_label_equals_one_of_two_actual_germs H.outside p C l rfl with h|h
    · exact build U hFutureU C.pos h.2 hRead
    · rw [hC,closure_empty] at h
      exact h.1.elim
  · have hFutureU : FutureTimelike H.g H.timeDirection p (chartBackward p p (U.frame (1,0))) := by rwa [hFU]
    have hFutureD : FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))) := by rwa [hFD]
    obtain ⟨C,hA,hB⟩ := U.original_corner_two_actual_opposite_quadrants_make_exact_branch_germs D
      (hFU.trans hFD.symm) he (hPD.trans hPU.symm) (hQD.trans hQU.symm) hn
    rcases original_local_exterior_any_label_equals_one_of_two_actual_germs H.outside p C l rfl with h|h
    · exact build U hFutureU C.pos h.2 hA
    · exact build D hFutureD C.neg h.2 hB

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_selected_corner_label_owns_both_smooth_physical_constraints_on_the_same_open_room
