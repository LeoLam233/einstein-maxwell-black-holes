import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_CENTER_NULL_NORMALS_R2
import TOD6_HORIZON_ACTUAL_CORNER_SAME_LIP_OPEN_SIDE_CLOSURE_R3

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The same two originally continued heights agree at each actual lip
   in the common jet room, not just at its center. -/
theorem same_box_continued_height_values_on_lip
    (B : H.OriginalOneSideCornerJetBox p) (y : SpaceModel) (hy : y ∈ ball (0:SpaceModel) B.v)
    (hY : (y,B.lip y) ∈ B.room) :
    (B.jp (y,B.lip y)).1 = B.bPlus (B.lip y • B.axis+y) ∧
    (B.jq (y,B.lip y)).1 = B.bPlus (B.lip y • B.axis+y) := by
  let A := originalCornerVerticalAffine B.axis
  let U := ball (0:SpaceModel) B.v
  let s : OriginalCornerVerticalDomain := (y,B.lip y)
  let W := B.room ∩ originalWedgeEpigraph B.lip U B.top
  have hTop := (B.sameSide y (ball_subset_closedBall hy)).1.2
  have hC : s ∈ closure W :=
    horizon_corner_same_lip_in_closure_written_open_side B.lip U B.room B.room_open y hy hY B.top hTop
  have hSub : W ⊆ B.room ∩ originalWedgeEpigraph B.lip (closedBall (0:SpaceModel) B.v) B.top := by
    rintro w ⟨hw,hwb,hwl,hwt⟩
    exact ⟨hw,ball_subset_closedBall hwb,hwl,hwt⟩
  have hP := original_wedge_continued_jet_value_is_actual_at_lip W s hC B.jp (B.bPlus ∘ A)
    ((B.jp_smooth s hY).contDiffAt (B.room_open.mem_nhds hY)).continuousAt
    (B.bpLip.continuous.comp A.continuous).continuousAt
    (fun w hw => congrArg Prod.fst (B.exactJets w (hSub hw)).1)
  have hQ := original_wedge_continued_jet_value_is_actual_at_lip W s hC B.jq (B.bMinus ∘ A)
    ((B.jq_smooth s hY).contDiffAt (B.room_open.mem_nhds hY)).continuousAt
    (B.bqLip.continuous.comp A.continuous).continuousAt
    (fun w hw => congrArg Prod.fst (B.exactJets w (hSub hw)).2)
  have hA : A s = B.lip y • B.axis+y := original_corner_vertical_affine_reads_actual_point B.axis y (B.lip y)
  change (B.jp s).1 = B.bPlus (A s) at hP
  change (B.jq s).1 = B.bMinus (A s) at hQ
  rw [hA] at hP hQ
  exact ⟨hP,hQ.trans (sub_eq_zero.mp (B.sameSide y (ball_subset_closedBall hy)).2.1).symm⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.same_box_continued_height_values_on_lip
