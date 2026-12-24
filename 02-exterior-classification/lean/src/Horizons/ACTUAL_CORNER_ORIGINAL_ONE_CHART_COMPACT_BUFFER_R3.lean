import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_WRITTEN_COORDINATE_WINDOW_R5
import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_EXTERIOR_POSITIVE_GAP_WINDOW_R6
import TOD6_HORIZON_ACTUAL_CORNER_SELECTED_ORIGINAL_AMBIENT_QUADRANT_CHART_R8
import TOD6_HORIZON_ACTUAL_SEPARATED_WRITTEN_QUADRANT_COFINAL_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_ORDINARY_SINGLE_BRANCH
import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_BRANCH_MODEL_CHART_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_PERSISTENT_SINGLE_PHYSICAL_BUFFER_R3
import TOD6_HORIZON_ACTUAL_CORNER_CANONICAL_QUADRANT_CLOSED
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

theorem original_corner_actual_one_sided_projection_has_physical_compact_buffer
    (U : H.OriginalOneSideCornerJetBox p)
    (hpos : ∀ᶠ x in 𝓝 (0:SpaceModel), 0 < (U.bPlus-U.bMinus) x →
      0 < fderiv ℝ (U.bPlus-U.bMinus) x U.axis) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧
      ∃ K : Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)), IsCompact K ∧
        OriginalExteriorSideGerm.point ⁻¹' W ⊆ K := by
  obtain ⟨e,A,heS,_he0,hAo,hAE,_hAS,hAL,hAQ,hAc⟩ :=
    U.same_box_selected_actual_side_original_ambient_quadrant_chart
  let P := U.sameBoxOriginalWrittenToPhysical
  let k := fun w : (OriginalCornerTransversePlane U.axis × ℝ) × ℝ =>
    w.1.2 • U.axis + (w.1.1:SpaceModel)
  have hk : Continuous k :=
    ((continuous_snd.comp continuous_fst).smul continuous_const).add
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  have hk0 : k 0 = 0 := by simp [k]
  have hKT : Tendsto k (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,hk0] using hk.continuousAt (x:=0)
  have hP := (hKT.comp U.original_corner_same_box_written_inverse_tendsto_zero).eventually hpos
  have hGap : ∀ᶠ q in 𝓝 p, q ∈ H.outside →
      0 < (U.bPlus-U.bMinus) (k (P.symm q)) := by
    simpa only [k,add_comm] using U.original_corner_actual_exterior_implies_eventual_positive_gap
  have hW : {q | q ∈ H.outside → q ∈ A} ∈ 𝓝 p := by
    filter_upwards [e.open_source.mem_nhds heS,U.original_corner_actual_written_coordinate_window,
      hGap,hP] with q hqe hw hg hp
    intro hE
    exact (hAL q hqe).mpr ⟨((U.sameSide _ hw.2.1).2.2 _ hw.2.2).mp
      ⟨hg hE,hp (hg hE)⟩,hE⟩
  obtain ⟨W,hWA,hWo,hWp⟩ := mem_nhds_iff.mp hW
  let V := W ∩ e.source
  have hVo : IsOpen V := hWo.inter e.open_source
  have hpV : p ∈ V := ⟨hWp,heS⟩
  have hVs : V ⊆ e.source := inter_subset_right
  have hAll (q : M) (hq : q ∈ V) :
      ∃ B : OriginalLocalExteriorBranchPair H.outside q, B.pos = A ∧ B.neg = ∅ := by
    exact ⟨originalLocalExteriorBranchPairOfSingle H.outside q A V (hVo.mem_nhds hq) hAo hAE
      (fun _ h => hWA h.2.1 h.1)
      (original_corner_written_quadrant_cofinal_connected_refinements e q (hVs hq) A hAQ),rfl,rfl⟩
  exact original_actual_persistent_single_model_produces_physical_buffer H.outside V A hVo p hpV
    hAll e originalCornerClosedQuadrant original_corner_exact_closed_quadrant_isClosed hVs
    (fun q hq => hAc q (hVs hq))

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.original_corner_actual_one_sided_projection_has_physical_compact_buffer