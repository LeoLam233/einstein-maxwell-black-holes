import TOD4_TOD5_S1_ACTUAL_SELECTED_CLOSED_CORNER_ROOM_HAS_TRUE_ORDER_AND_BOTH_FACE_READS

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

/-- The normalized receiving frame really preserves the closed
selected wedge and both face labels of the same original room.
A point on either ordinary face therefore lies over a strict
gap rather than silently using the opposite spatial half. -/
theorem actualS1_same_normalized_selected_closed_wedge_reads_actual_order_and_ordinary_gap
    (D : H.OriginalOneSideCornerJetBox p) (side : Set M) (sideD : side⊆H.outside)
    (same : ∀ᶠ q in 𝓝 p,q∈side ↔
      D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel) <
        (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q∈H.outside)
    (A : (ℝ×SpaceModel)≃L[ℝ]SpaceTimeModel) (k : ℝ) (k0 : 0<k)
    (J : SpaceModel≃L[ℝ]SpaceModel) (d : SpaceModel→L[ℝ]ℝ)
    (track : ∀ t x,A.symm (D.frame (t,x))=(k*t+d x,J x)) :
    let lo := fun x=>k*D.lowerSpatialContinuation (J.symm x)+d (J.symm x)
    let hi := fun x=>k*D.upperSpatialContinuation (J.symm x)+d (J.symm x)
    let e := extChartAt STModel p
    let w := fun q=>A.symm (e q-e p)
    ∀ᶠ q in 𝓝 p,q∈closure side→
      lo (w q).2≤(w q).1 ∧ (w q).1≤hi (w q).2 ∧
      (q∈H.HplusClosed ↔ (w q).1=hi (w q).2) ∧
      (q∈H.HminusClosed ↔ (w q).1=lo (w q).2) ∧
      ((q∈H.HplusClosed ∧ q∉H.HminusClosed) ∨ (q∈H.HminusClosed ∧ q∉H.HplusClosed)→
        lo (w q).2<hi (w q).2) := by
  intro lo hi e w
  let ξ := fun q=>D.frame.symm (e q-e p)
  have Q (q : M) : w q=(k*(ξ q).1+d (ξ q).2,J (ξ q).2) := by
    rw [←track]
    change A.symm (e q-e p)=A.symm (D.frame (D.frame.symm (e q-e p)))
    rw [D.frame.apply_symm_apply]
  have E (q : M) : lo (w q).2=k*D.lowerSpatialContinuation (ξ q).2+d (ξ q).2 ∧
      hi (w q).2=k*D.upperSpatialContinuation (ξ q).2+d (ξ q).2 := by
    rw [Q]
    simp [lo,hi,J.symm_apply_apply]
  filter_upwards [D.actualS1_same_selected_closed_corner_keeps_true_height_order_and_both_faces side sideD same] with q N X
  obtain ⟨L,U,HP,HM⟩ := N X
  have W := congrArg Prod.fst (Q q)
  have L' : lo (w q).2≤(w q).1 := by
    rw [(E q).1,W]
    exact add_le_add (mul_le_mul_of_nonneg_left L k0.le) le_rfl
  have U' : (w q).1≤hi (w q).2 := by
    rw [(E q).2,W]
    exact add_le_add (mul_le_mul_of_nonneg_left U k0.le) le_rfl
  have HP' : q∈H.HplusClosed ↔ (w q).1=hi (w q).2 := by
    rw [(E q).2,W,HP]
    constructor
    · exact fun E=>congrArg (fun x=>k*x+d (ξ q).2) E
    · exact fun E=>mul_left_cancel₀ k0.ne' (add_right_cancel E)
  have HM' : q∈H.HminusClosed ↔ (w q).1=lo (w q).2 := by
    rw [(E q).1,W,HM]
    constructor
    · exact fun E=>congrArg (fun x=>k*x+d (ξ q).2) E
    · exact fun E=>mul_left_cancel₀ k0.ne' (add_right_cancel E)
  refine ⟨L',U',HP',HM',?_⟩
  rintro (⟨A,B⟩|⟨A,B⟩)
  · exact lt_of_le_of_ne (L'.trans U') (fun Z=>B (HM'.mpr ((HP'.mp A).trans Z.symm)))
  · exact lt_of_le_of_ne (L'.trans U') (fun Z=>B (HP'.mpr ((HM'.mp A).trans Z)))

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actualS1_same_normalized_selected_closed_wedge_reads_actual_order_and_ordinary_gap
