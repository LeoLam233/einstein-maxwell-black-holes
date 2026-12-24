import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_OPPOSITE_COORDINATE_SLOTS_R7
import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_OPPOSITE_LABELS_SIGN_R2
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
theorem original_corner_actual_quadrant_labels_read_one_derivative
    (U D : H.OriginalOneSideCornerJetBox p) (hF : U.frame = D.frame)
    (he : D.axis = -U.axis) (hp : D.bPlus = U.bPlus) (hm : D.bMinus = U.bMinus)
    (q : M) (hq : q ∈ U.sameBoxOriginalWrittenToPhysical.target)
    (A B : Prop) :
    let w := U.sameBoxOriginalWrittenToPhysical.symm q
    let z := D.sameBoxOriginalWrittenToPhysical.symm q
    let y := (w.1.1:SpaceModel)
    let t := w.1.2
    let x := t • U.axis+y
    let v := fderiv ℝ (U.bPlus-U.bMinus) x U.axis
    y ∈ closedBall (0:SpaceModel) U.v → y ∈ closedBall (0:SpaceModel) D.v →
    t ∈ Ioo (-U.top) U.top → -t ∈ Ioo (-D.top) D.top →
    (q ∈ H.outside → 0 < (U.bPlus-U.bMinus) x) →
    (A ↔ U.lip y < t ∧ q ∈ H.outside) →
    (B ↔ D.lip (z.1.1:SpaceModel) < z.1.2 ∧ q ∈ H.outside) →
    (A ↔ 0 < v ∧ q ∈ H.outside) ∧ (B ↔ v < 0 ∧ q ∈ H.outside) := by
  dsimp only
  intro hyU hyD htU htD hgap hA hB
  obtain ⟨hY,hT,_⟩ := U.original_corner_same_physical_point_has_exact_opposite_axis_coordinates D hF he q hq
  rw [hY,hT] at hB
  constructor
  · rw [hA]
    constructor
    · rintro ⟨h,hE⟩
      exact ⟨(U.original_corner_same_exterior_labels_are_exact_derivative_signs D hp hm he _ _
        hyU hyD htU htD (hgap hE)).1.mp h,hE⟩
    · rintro ⟨h,hE⟩
      exact ⟨(U.original_corner_same_exterior_labels_are_exact_derivative_signs D hp hm he _ _
        hyU hyD htU htD (hgap hE)).1.mpr h,hE⟩
  · rw [hB]
    constructor
    · rintro ⟨h,hE⟩
      exact ⟨(U.original_corner_same_exterior_labels_are_exact_derivative_signs D hp hm he _ _
        hyU hyD htU htD (hgap hE)).2.mp h,hE⟩
    · rintro ⟨h,hE⟩
      exact ⟨(U.original_corner_same_exterior_labels_are_exact_derivative_signs D hp hm he _ _
        hyU hyD htU htD (hgap hE)).2.mpr h,hE⟩

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.original_corner_actual_quadrant_labels_read_one_derivative