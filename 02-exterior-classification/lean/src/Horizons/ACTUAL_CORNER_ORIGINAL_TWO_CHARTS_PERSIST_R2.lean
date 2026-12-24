import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_QUADRANTS_ONE_DERIVATIVE_R9
import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_WRITTEN_COORDINATE_WINDOW_R5
import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_EXTERIOR_POSITIVE_GAP_WINDOW_R6
import TOD6_HORIZON_ACTUAL_CORNER_SELECTED_ORIGINAL_AMBIENT_QUADRANT_CHART_R8
import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_TWO_SIGNS_COMMON_PARTITION_R2
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

theorem original_corner_two_actual_opposite_quadrants_persist_on_common_window
    (U D : H.OriginalOneSideCornerJetBox p) (hF : U.frame = D.frame)
    (he : D.axis = -U.axis) (hp : D.bPlus = U.bPlus) (hm : D.bMinus = U.bMinus)
    (hn : ∀ᶠ x in 𝓝 (0:SpaceModel), 0 < (U.bPlus-U.bMinus) x →
      fderiv ℝ (U.bPlus-U.bMinus) x U.axis ≠ 0) :
    ∃ (e : OpenPartialHomeomorph M (OriginalCornerTransversePlane U.axis × (ℝ × ℝ)))
      (f : OpenPartialHomeomorph M (OriginalCornerTransversePlane D.axis × (ℝ × ℝ)))
      (W : Set M), IsOpen W ∧ p ∈ W ∧ W ⊆ e.source ∧ W ⊆ f.source ∧
      e p = 0 ∧ f p = 0 ∧
      (∀ w ∈ W, ¬(e w ∈ originalCornerPositiveQuadrant ∧ f w ∈ originalCornerPositiveQuadrant)) ∧
      (∀ w ∈ W, w ∈ H.outside ↔ e w ∈ originalCornerPositiveQuadrant ∨
        f w ∈ originalCornerPositiveQuadrant) ∧
      (∀ w ∈ W, w ∈ closure (e.source ∩ e ⁻¹' originalCornerPositiveQuadrant) ↔
        e w ∈ originalCornerClosedQuadrant) ∧
      (∀ w ∈ W, w ∈ closure (f.source ∩ f ⁻¹' originalCornerPositiveQuadrant) ↔
        f w ∈ originalCornerClosedQuadrant) := by
  obtain ⟨e,A,heS,he0,_hAo,_hAE,hAS,hAL,hAQ,hAc⟩ :=
    U.same_box_selected_actual_side_original_ambient_quadrant_chart
  obtain ⟨f,B,hfS,hf0,_hBo,_hBE,hBS,hBL,hBQ,hBc⟩ :=
    D.same_box_selected_actual_side_original_ambient_quadrant_chart
  let P := U.sameBoxOriginalWrittenToPhysical
  let k := fun w : (OriginalCornerTransversePlane U.axis × ℝ) × ℝ =>
    w.1.2 • U.axis + (w.1.1:SpaceModel)
  let v := fun q : M => fderiv ℝ (U.bPlus-U.bMinus) (k (P.symm q)) U.axis
  have hk : Continuous k :=
    (((continuous_snd.comp continuous_fst).smul continuous_const).add
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))
  have hk0 : k 0 = 0 := by simp [k]
  have hKT : Tendsto k (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,hk0] using hk.continuousAt (x:=0)
  have hnv := (hKT.comp U.original_corner_same_box_written_inverse_tendsto_zero).eventually hn
  have hGap : ∀ᶠ q in 𝓝 p, q ∈ H.outside →
      0 < (U.bPlus-U.bMinus) (k (P.symm q)) := by
    simpa only [k,add_comm] using U.original_corner_actual_exterior_implies_eventual_positive_gap
  have hSigns : ∀ᶠ q in 𝓝 p,
      (q ∈ H.outside → v q ≠ 0) ∧
      (e q ∈ originalCornerPositiveQuadrant ↔ 0 < v q ∧ q ∈ H.outside) ∧
      (f q ∈ originalCornerPositiveQuadrant ↔ v q < 0 ∧ q ∈ H.outside) := by
    filter_upwards [U.original_corner_actual_written_coordinate_window,
      D.original_corner_actual_written_coordinate_window,hGap,hnv,
      e.open_source.mem_nhds heS,f.open_source.mem_nhds hfS] with q hU hD hg hnon hqe hqf
    have hL := U.original_corner_same_physical_point_has_exact_opposite_axis_coordinates D hF he q hU.1
    dsimp only at hL
    have hDy := hD.2.1
    have hDt := hD.2.2
    rw [hL.1] at hDy
    rw [hL.2.1] at hDt
    have hQ := U.original_corner_actual_quadrant_labels_read_one_derivative D hF he hp hm q hU.1
      (e q ∈ originalCornerPositiveQuadrant) (f q ∈ originalCornerPositiveQuadrant)
      hU.2.1 hDy hU.2.2 hDt hg
      ((hAQ q hqe).symm.trans (hAL q hqe)) ((hBQ q hqf).symm.trans (hBL q hqf))
    exact ⟨fun hq => hnon (hg hq),hQ⟩
  obtain ⟨W,hWo,hWp,hWe,hWf,hDis,hUnion⟩ :=
    original_actual_same_two_signs_produce_common_open_chart_partition H.outside p e f heS hfS v hSigns
  have hA : A = e.source ∩ e ⁻¹' originalCornerPositiveQuadrant := by
    ext q
    exact ⟨fun hq => ⟨hAS hq,(hAQ q (hAS hq)).mp hq⟩,
      fun hq => (hAQ q hq.1).mpr hq.2⟩
  have hB : B = f.source ∩ f ⁻¹' originalCornerPositiveQuadrant := by
    ext q
    exact ⟨fun hq => ⟨hBS hq,(hBQ q (hBS hq)).mp hq⟩,
      fun hq => (hBQ q hq.1).mpr hq.2⟩
  refine ⟨e,f,W,hWo,hWp,hWe,hWf,he0,hf0,hDis,hUnion,?_,?_⟩
  · intro q hq
    rw [←hA]
    exact hAc q (hWe hq)
  · intro q hq
    rw [←hB]
    exact hBc q (hWf hq)

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.original_corner_two_actual_opposite_quadrants_persist_on_common_window