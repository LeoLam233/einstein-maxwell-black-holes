import TOD6_OTHER_END_ACTUAL_SELECTED_LABEL_EXACT_SIGNED_FUNCTIONS_AND_PREDICATE
import TOD6_OTHER_END_ACTUAL_SAME_NEARBY_LIP_ORIGINAL_SELECTED_CLOSURE_R4
import TOD6_OTHER_END_ACTUAL_REAL_LABEL_STATIONARY_CLOSURE_NEAR_LIP_R2
import TOD6_OTHER_END_ACTUAL_SIGNED_FUNCTIONS_READ_SAME_NEAR_LIP_R2
import TOD6_OTHER_END_ACTUAL_WRITTEN_SIGNED_SMOOTH_COMMON_OPEN_ROOM_R3
import TOD6_OTHER_END_ACTUAL_NATIVE_NEAR_LIP_CHART_EXACT_R3
import TOD6_OTHER_END_ACTUAL_WRITTEN_KILLING_TWO_SIGNED_CONORMALS_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput

/-- Preserve the exact signed marked side needed for the original Poincaré primitive while transporting the genuine stationary field along the same lip. -/
theorem kn_actual_the_same_marked_finite_corner_produces_its_real_future_frame_the_exact_side_predicate_and_the_original_Killing_lip_kernels_without_forgetting_the_selected_side_between_existential_choices
    (H : ClassificationInput (M:=M) (S:=S))
    (l : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hP : l.point ∈ H.HplusClosed) (hM : l.point ∈ H.HminusClosed) :
    let p := l.point
    ∃ D : H.OriginalOneSideCornerJetBox p,
      FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
      ∃ side : Set M, ∃ f g : SpaceTimeModel → ℝ,
      IsOpen side ∧ p ∈ closure side ∧ side ⊆ H.outside ∧ l.germ = 𝓝[side] p ∧
      (∀ᶠ q in 𝓝 p, q ∈ side ↔
        D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel) <
          (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q ∈ H.outside) ∧
      f (extChartAt STModel p p) = 0 ∧ g (extChartAt STModel p p) = 0 ∧
      ContDiffAt ℝ ∞ f (extChartAt STModel p p) ∧ ContDiffAt ℝ ∞ g (extChartAt STModel p p) ∧
      fderiv ℝ f (extChartAt STModel p p) = originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0) ∧
      fderiv ℝ g (extChartAt STModel p p) = -originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0) ∧
      (∀ᶠ q in 𝓝 p, q ∈ side ↔ 0 < f (extChartAt STModel p q) ∧ 0 < g (extChartAt STModel p q)) ∧
      let V := OriginalCornerTransversePlane D.axis
      let z := extChartAt STModel p p
      let J := fun y : V => z+D.frame (D.timeActualLip y,D.spatialActualLip y)
      ∀ᶠ y in 𝓝 (0:V),
        let K := Tod4.writtenGenerator H.flow p (J y)
        originalCornerAmbientConormal D.frame
          (fderiv ℝ D.lowerSpatialContinuation (D.spatialActualLip y)) K = 0 ∧
        originalCornerAmbientConormal D.frame
          (fderiv ℝ D.upperSpatialContinuation (D.spatialActualLip y)) K = 0 := by
  intro p
  let e := extChartAt STModel p
  obtain ⟨D,hFuture,A,f,g,hAO,hC,hIn,hLabel,hPred,hRF,hRG,hf0,hg0,hf,hg,hdf,hdg,hSign⟩ :=
    H.other_end_actual_selected_corner_keeps_original_side_predicate_and_exact_signed_heights l hP hM
  let V := OriginalCornerTransversePlane D.axis
  let J := fun y : V => e p+D.frame (D.timeActualLip y,D.spatialActualLip y)
  let P := D.sameBoxOriginalWrittenToPhysical
  let Z := fun y : V => ((y,D.lip (y:SpaceModel)),D.timeActualLip y)
  let q : V → M := P ∘ Z
  obtain ⟨hQ,hChart⟩ := D.other_end_actual_native_near_lip_chart_exact
  obtain ⟨B,_hBo,_hBi,hBP,hBJ⟩ := D.other_end_actual_same_nearby_lip_is_in_original_selected_side_closure
  have hEq : ∀ᶠ r in 𝓝 p, r ∈ B ↔ r ∈ A := by
    filter_upwards [hPred,hBP] with r hA hB
    exact hB.trans hA.symm
  obtain ⟨W,hWo,hWp,hCl⟩ := other_end_actual_locally_same_side_has_locally_same_closure B A hEq
  have hAQ : ∀ᶠ y in 𝓝 (0:V), q y ∈ closure A := by
    filter_upwards [(show Tendsto q (𝓝 (0:V)) (𝓝 p) from hQ).eventually (hWo.mem_nhds hWp),hBJ] with y hy hB
    exact (hCl (q y) hy).mp hB
  have hOr := H.other_end_actual_separated_label_stationary_near_same_lip l A hLabel q 0 hQ hAQ
  have hRows := D.other_end_actual_two_signed_heights_and_conormals_on_same_near_lip f g hRF hRG
  obtain ⟨U,hUo,hUp,_hUS,hFC,hGC,hD,hU⟩ :=
    other_end_actual_common_open_sign_room_of_written_smooth_germs p A f g hf hg hSign
  refine ⟨D,hFuture,A,f,g,hAO,hC,hIn,hLabel,hPred,hf0,hg0,hf,hg,hdf,hdg,hSign,?_⟩
  filter_upwards [(show Tendsto q (𝓝 (0:V)) (𝓝 p) from hQ).eventually (hUo.mem_nhds hUp),
    hChart,hOr,hRows] with y hy hCh hOrbit hRow
  have hz : J y ∈ e.target := hCh.1
  have hRead : e.symm (J y) = q y := hCh.2.1
  have hzU : J y ∈ e '' U := ⟨q y,hy,hCh.2.2⟩
  have hside (m : M) (hm : m ∈ A ∩ U) :
      0 ≤ f (e m) ∧ 0 ≤ g (e m) := by
    obtain ⟨a,b⟩ := (hU m hm.2).mp hm.1
    exact ⟨a.le,b.le⟩
  obtain ⟨h₁,h₂⟩ := H.other_end_actual_written_Killing_annihilates_same_signed_constraints
    p A U hUo f g hside (J y) hz (hRead.symm ▸ hy) (by rw [hRead]; exact hOrbit)
    hFC hGC (hD _ hzU).1 (hD _ hzU).2 hRow.1 hRow.2.1
  rw [hRow.2.2.1] at h₁
  rw [hRow.2.2.2,neg_apply] at h₂
  exact ⟨h₁,neg_eq_zero.mp h₂⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.kn_actual_the_same_marked_finite_corner_produces_its_real_future_frame_the_exact_side_predicate_and_the_original_Killing_lip_kernels_without_forgetting_the_selected_side_between_existential_choices
