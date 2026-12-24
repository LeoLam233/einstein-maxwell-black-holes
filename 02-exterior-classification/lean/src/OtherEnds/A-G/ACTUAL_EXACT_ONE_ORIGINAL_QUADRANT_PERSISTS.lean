import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_WRITTEN_COORDINATE_WINDOW_R5
import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_EXTERIOR_POSITIVE_GAP_WINDOW_R6
import TOD6_HORIZON_ACTUAL_CORNER_SELECTED_ORIGINAL_AMBIENT_QUADRANT_CHART_R8
import TOD6_HORIZON_ACTUAL_SEPARATED_WRITTEN_QUADRANT_COFINAL_R2
import TOD6_HORIZON_ACTUAL_SEPARATED_ORDINARY_SINGLE_BRANCH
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

theorem other_end_actual_one_original_quadrant_has_persistent_germ
    (U : H.OriginalOneSideCornerJetBox p)
    (hpos : ∀ᶠ x in 𝓝 (0:SpaceModel), 0 < (U.bPlus-U.bMinus) x →
      0 < fderiv ℝ (U.bPlus-U.bMinus) x U.axis) :
    ∃ U₀ A : Set M, IsOpen U₀ ∧ p ∈ U₀ ∧
      (∀ q ∈ U₀, ∃ C : OriginalLocalExteriorBranchPair H.outside q, C.pos = A ∧ C.neg = ∅) ∧
      (∀ q ∈ U₀, q ∈ A ↔
        U.lip ((U.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel) <
          (U.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q ∈ H.outside) := by
  obtain ⟨e,A,heS,_he0,hAo,hAE,_hAS,hAL,hAQ,_hAc⟩ :=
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
  obtain ⟨W,hWt,hWo,hWp⟩ := mem_nhds_iff.mp hW
  let U₀ := W ∩ e.source
  have hU : IsOpen U₀ := hWo.inter e.open_source
  refine ⟨U₀,A,hU,⟨hWp,heS⟩,?_,fun q hq => hAL q hq.2⟩
  intro q hq
  have hWq : U₀ ∈ 𝓝 q := hU.mem_nhds hq
  let B := originalLocalExteriorBranchPairOfSingle H.outside q A U₀ hWq hAo hAE
    (fun u h => hWt h.2.1 h.1) (original_corner_written_quadrant_cofinal_connected_refinements e q hq.2 A hAQ)
  exact ⟨B,rfl,rfl⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.other_end_actual_one_original_quadrant_has_persistent_germ