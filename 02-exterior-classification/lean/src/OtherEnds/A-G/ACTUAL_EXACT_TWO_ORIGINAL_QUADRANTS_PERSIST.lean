import TOD6_OTHER_END_ACTUAL_EVENTUAL_QUADRANTS_PERSIST_WHOLE_ROOM
import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_QUADRANTS_ONE_DERIVATIVE_R9
import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_WRITTEN_COORDINATE_WINDOW_R5
import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_EXTERIOR_POSITIVE_GAP_WINDOW_R6
import TOD6_HORIZON_ACTUAL_CORNER_SELECTED_ORIGINAL_AMBIENT_QUADRANT_CHART_R8
import TOD6_HORIZON_ACTUAL_SEPARATED_EVENTUAL_SIGN_KEEP_GERMS_R2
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

theorem other_end_actual_two_original_quadrants_have_persistent_germs
    (U D : H.OriginalOneSideCornerJetBox p) (hF : U.frame = D.frame)
    (he : D.axis = -U.axis) (hp : D.bPlus = U.bPlus) (hm : D.bMinus = U.bMinus)
    (hn : ∀ᶠ x in 𝓝 (0:SpaceModel), 0 < (U.bPlus-U.bMinus) x →
      fderiv ℝ (U.bPlus-U.bMinus) x U.axis ≠ 0) :
    ∃ U₀ A B : Set M, IsOpen U₀ ∧ p ∈ U₀ ∧
      (∀ q ∈ U₀, ∃ C : OriginalLocalExteriorBranchPair H.outside q, C.pos = A ∧ C.neg = B) ∧
      (∀ q ∈ U₀, q ∈ A ↔
        U.lip ((U.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel) <
          (U.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q ∈ H.outside) ∧
      (∀ q ∈ U₀, q ∈ B ↔
        D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel) <
          (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q ∈ H.outside) := by
  obtain ⟨e,A,heS,_he0,_hAo,_hAE,_hAS,hAL,hAQ,_hAc⟩ :=
    U.same_box_selected_actual_side_original_ambient_quadrant_chart
  obtain ⟨f,B,hfS,_hf0,_hBo,_hBE,_hBS,hBL,hBQ,_hBc⟩ :=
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
  have hSigns : ∀ᶠ w in 𝓝 p,
      (w ∈ H.outside → v w ≠ 0) ∧
      (e w ∈ originalCornerPositiveQuadrant ↔ 0 < v w ∧ w ∈ H.outside) ∧
      (f w ∈ originalCornerPositiveQuadrant ↔ v w < 0 ∧ w ∈ H.outside) := by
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

  obtain ⟨U₀,ho,hp₀,hAe,hBf,hPair⟩ := other_end_actual_eventual_original_quadrants_persist_on_whole_room
    H.outside p e f heS hfS v hSigns
  refine ⟨U₀,U₀ ∩ e ⁻¹' originalCornerPositiveQuadrant,
    U₀ ∩ f ⁻¹' originalCornerPositiveQuadrant,ho,hp₀,hPair,?_,?_⟩
  · intro q hq
    exact (and_iff_right hq).trans (((hAQ q (hAe hq)).symm).trans (hAL q (hAe hq)))
  · intro q hq
    exact (and_iff_right hq).trans (((hBQ q (hBf hq)).symm).trans (hBL q (hBf hq)))

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.other_end_actual_two_original_quadrants_have_persistent_germs