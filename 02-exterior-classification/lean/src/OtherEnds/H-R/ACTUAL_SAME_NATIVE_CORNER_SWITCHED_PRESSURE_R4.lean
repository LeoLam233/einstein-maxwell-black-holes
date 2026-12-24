import TOD6_OTHER_END_ACTUAL_TRUE_BOTH_RAISED_ROW_PRESSURES_AGREE_AT_CORNER_R5
import TOD6_OTHER_END_ACTUAL_NATIVE_KID_FRAME_METRIC_BLOCK
import TOD6_OTHER_END_ACTUAL_NATIVE_KID_SKEW_MATRIX_LIMIT_R2

open Set Filter Function
open scoped Topology Manifold Matrix BigOperators
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Same original corner: switching active signed constraint does not
alter either raised time-row pressure, in the literal AF metric slots. -/
theorem OriginalKIDEndContext.other_end_actual_corner_both_native_pressure_switches_agree
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x : SpaceModel)
    (s a b : ℝ) (v w : Ix3 → ℝ)
    (hBlock : Q.actualOtherEndNativeFrameMetric x = otherEndNormalCutBlock (Q.endMetric x))
    (hh : IsUnit (Q.endMetric x).det) (hSym : ∀ i j, Q.endMetric x i j = Q.endMetric x j i) :
    let G := Q.actualOtherEndNativeFrameMetric x
    let F := Q.actualOtherEndNativeKillingSkewMatrix x
    let D := physicalPointDual G F s
    let k : Ix4 → ℝ := Fin.cases (1:ℝ) v
    let l : Ix4 → ℝ := Fin.cases (1:ℝ) w
    (∀ j, ∑ i, k i*F i j = a*(∑ i, k i*G i j)) →
    (∀ j, ∑ i, l i*F i j = (-a)*(∑ i, l i*G i j)) →
    (∀ j, ∑ i, k i*D i j = b*(∑ i, k i*G i j)) →
    (∀ j, ∑ i, l i*D i j = (-b)*(∑ i, l i*G i j)) →
    ∀ dual : Bool,
      let U := fun i => otherEndNativeRaisedTimeRow s dual i (G,F)
      (∑ i : Ix3, ∑ j : Ix3, U i*(-v j)*Q.endMetric x i j) =
      (∑ i : Ix3, ∑ j : Ix3, U i*w j*Q.endMetric x i j) := by
  dsimp only
  rw [hBlock]
  intro hv hw hdv hdw dual
  have h := other_end_actual_original_and_dual_raised_time_rows_pay_same_inward_pressures
    (Q.endMetric x) (Q.actualOtherEndNativeKillingSkewMatrix x) s a b hh hSym
    (Q.actual_other_end_native_Killing_matrix_is_alternating x) v w hv hw hdv hdw
  cases dual
  · exact h.1.trans h.2.1.symm
  · exact h.2.2.1.trans h.2.2.2.symm

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_corner_both_native_pressure_switches_agree