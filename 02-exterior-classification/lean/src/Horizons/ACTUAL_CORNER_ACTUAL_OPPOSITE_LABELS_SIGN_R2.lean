import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_ONE_SIDE_JET_BOX
open Set Filter Function Metric
open scoped Topology Manifold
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
theorem original_corner_same_exterior_labels_are_exact_derivative_signs
    (U D : H.OriginalOneSideCornerJetBox p)
    (hp : D.bPlus = U.bPlus) (hq : D.bMinus = U.bMinus)
    (he : D.axis = -U.axis) (y : SpaceModel) (t : ℝ)
    (hyU : y ∈ closedBall (0:SpaceModel) U.v)
    (hyD : y ∈ closedBall (0:SpaceModel) D.v)
    (htU : t ∈ Ioo (-U.top) U.top) (htD : -t ∈ Ioo (-D.top) D.top)
    (hG : 0 < (U.bPlus-U.bMinus) (t • U.axis + y)) :
    (U.lip y < t ↔ 0 < fderiv ℝ (U.bPlus-U.bMinus) (t • U.axis+y) U.axis) ∧
    (D.lip y < -t ↔ fderiv ℝ (U.bPlus-U.bMinus) (t • U.axis+y) U.axis < 0) := by
  have hU := (U.sameSide y hyU).2.2 t htU
  have hD := (D.sameSide y hyD).2.2 (-t) htD
  simp only [hp,hq,he,neg_smul,smul_neg,neg_neg,map_neg] at hD
  exact ⟨hU.symm.trans (and_iff_right hG),
    hD.symm.trans ((and_iff_right hG).trans (neg_pos))⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.original_corner_same_exterior_labels_are_exact_derivative_signs