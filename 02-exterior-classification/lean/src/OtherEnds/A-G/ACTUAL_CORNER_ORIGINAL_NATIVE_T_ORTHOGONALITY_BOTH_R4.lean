import TOD6_OTHER_END_ACTUAL_CORNER_REAL_KILLING_ZERO_SAME_RAISED_NULLS_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_KILLING_PAIR_READS_NORMALIZED_NULL_R5
open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Exact native lower-Killing contractions at the same original
corner once its true raised vectors have been normalized in the original
normal-plus-cut frame. -/
theorem OriginalKIDEndContext.other_end_actual_same_corner_two_native_T_contractions_zero
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x v w : SpaceModel)
    (D : Q.raw.OriginalOneSideCornerJetBox (Q.selectedEnd.ι x)) :
    let p := Q.selectedEnd.ι x
    let G := coordTensor Q.raw.g p
    let z := extChartAt STModel p p
    let J := mfderiv CutModel STModel Q.selectedEnd.ι x
    let n := Q.selectedEnd.normal x
    let qNeg := originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0)
    let qPos := originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0)
    (∃ c : ℝ, 0 < c ∧ chartBackward p p (-chartGradient G qNeg z) = c • (n+J v)) →
    (∃ c : ℝ, 0 < c ∧ chartBackward p p (-chartGradient G qPos z) = c • (n+J w)) →
    (∑ i : Ix4, Q.normOriginalKIDValueVec x i * Fin.cases 1 (fun j : Ix3 => v j) i) = 0 ∧
    (∑ i : Ix4, Q.normOriginalKIDValueVec x i * Fin.cases 1 (fun j : Ix3 => w j) i) = 0 := by
  intro p G z J n qNeg qPos hV hW
  obtain ⟨c,hc,hCv⟩ := hV
  obtain ⟨d,hd,hDw⟩ := hW
  obtain ⟨hT₁,hT₂⟩ := D.actual_corner_original_Killing_pairs_zero_with_same_raised_nulls
  change Q.raw.g p (Q.raw.T p) (chartBackward p p (-chartGradient G qNeg z)) = 0 at hT₁
  change Q.raw.g p (Q.raw.T p) (chartBackward p p (-chartGradient G qPos z)) = 0 at hT₂
  rw [hCv,map_smul] at hT₁
  change c * Q.raw.g p (Q.raw.T p) (n+J v) = 0 at hT₁
  rw [hDw,map_smul] at hT₂
  change d * Q.raw.g p (Q.raw.T p) (n+J w) = 0 at hT₂
  constructor
  · rw [Q.other_end_actual_native_killing_pair_reads_normalized_null]
    exact (mul_eq_zero.mp hT₁).resolve_left hc.ne'
  · rw [Q.other_end_actual_native_killing_pair_reads_normalized_null]
    exact (mul_eq_zero.mp hT₂).resolve_left hd.ne'

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_same_corner_two_native_T_contractions_zero
