import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_WRITTEN_INVERSE_TENDSTO_R6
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

omit [MeasurableSpace M] [BorelSpace M] in
theorem original_corner_actual_written_coordinate_window
    (U : H.OriginalOneSideCornerJetBox p) :
    let P := U.sameBoxOriginalWrittenToPhysical
    ∀ᶠ q in 𝓝 p, q ∈ P.target ∧
      ((P.symm q).1.1:SpaceModel) ∈ closedBall (0:SpaceModel) U.v ∧
      (P.symm q).1.2 ∈ Ioo (-U.top) U.top := by
  dsimp only
  let P := U.sameBoxOriginalWrittenToPhysical
  let k := fun w : (OriginalCornerTransversePlane U.axis × ℝ) × ℝ =>
    ((w.1.1:SpaceModel),w.1.2)
  have hk : Continuous k := (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
    (continuous_snd.comp continuous_fst)
  have hk0 : k 0 = 0 := by simp [k]
  have hKT : Tendsto k (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,hk0] using hk.continuousAt (x:=0)
  have hBox : ball (0:SpaceModel) U.v ×ˢ Ioo (-U.top) U.top ∈ 𝓝 (0:SpaceModel × ℝ) :=
    (isOpen_ball.prod isOpen_Ioo).mem_nhds
      ⟨mem_ball_self U.v_pos,⟨neg_lt_zero.mpr U.top_pos,U.top_pos⟩⟩
  have hvalid := (hKT.comp U.original_corner_same_box_written_inverse_tendsto_zero).eventually hBox
  have hP0 := U.same_box_original_written_to_physical_zero
  have hpT : p ∈ P.target := Eq.mp (congrArg (fun q : M => q ∈ P.target) hP0.2) (P.map_source hP0.1)
  filter_upwards [P.open_target.mem_nhds hpT,hvalid] with q hq hv
  exact ⟨hq,ball_subset_closedBall hv.1,hv.2⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.original_corner_actual_written_coordinate_window