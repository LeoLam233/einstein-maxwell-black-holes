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
theorem original_corner_actual_exterior_implies_eventual_positive_gap
    (U : H.OriginalOneSideCornerJetBox p) :
    let P := U.sameBoxOriginalWrittenToPhysical
    let spatial := fun q : M => ((P.symm q).1.1 : SpaceModel)+(P.symm q).1.2 • U.axis
    ∀ᶠ q in 𝓝 p, q ∈ H.outside → 0 < (U.bPlus-U.bMinus) (spatial q) := by
  dsimp only
  let P := U.sameBoxOriginalWrittenToPhysical
  let k := fun w : (OriginalCornerTransversePlane U.axis × ℝ) × ℝ =>
    (w.2, (w.1.1:SpaceModel)+w.1.2 • U.axis)
  have hk : Continuous k := continuous_snd.prodMk
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).add
      ((continuous_snd.comp continuous_fst).smul continuous_const))
  have hk0 : k 0 = 0 := by simp [k]
  have hKT : Tendsto k (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,hk0] using hk.continuousAt (x:=0)
  have hBox : Ioo (-U.d) U.d ×ˢ ball (0:SpaceModel) U.R ∈ 𝓝 (0:ℝ × SpaceModel) :=
    (isOpen_Ioo.prod isOpen_ball).mem_nhds
      ⟨⟨neg_lt_zero.mpr U.d_pos,U.d_pos⟩,mem_ball_self U.R_pos⟩
  have hvalid := (hKT.comp U.original_corner_same_box_written_inverse_tendsto_zero).eventually hBox
  have hP0 := U.same_box_original_written_to_physical_zero
  have hpT : p ∈ P.target := Eq.mp (congrArg (fun q : M => q ∈ P.target) hP0.2) (P.map_source hP0.1)
  filter_upwards [P.open_target.mem_nhds hpT,hvalid] with q hq hv hE
  change k (P.symm q) ∈ Ioo (-U.d) U.d ×ˢ ball (0:SpaceModel) U.R at hv
  have hA := (U.actual (k (P.symm q)) hv).1
  have hPQ : (extChartAt STModel p).symm
      (extChartAt STModel p p+U.frame (k (P.symm q))) = q := by
    rw [← U.same_box_original_spatial_time_frame_reads_coordinates (P.symm q),
      ← U.same_box_original_written_to_physical_exact]
    exact P.right_inv hq
  rw [hPQ] at hA
  exact sub_pos.mpr ((hA.mp hE).1.trans (hA.mp hE).2)

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.original_corner_actual_exterior_implies_eventual_positive_gap