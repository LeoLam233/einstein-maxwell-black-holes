import TOD6_OTHER_END_ACTUAL_SAME_CUT_TWO_SIGNED_PRESSURES_COMPATIBLE_R2
open Set Filter Function
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- In this fixed chart convention the two eigenvalues of the first null row
are the negatives of the base and dual pressures of the same second inward
normal. The signs matter when transferring the two pressures to four rows. -/
theorem OriginalKIDEndContext.other_end_actual_both_corner_eigenvalues_match_signed_same_normal_pairings
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x : SpaceModel) (s a b : ℝ)
    (v w : SpaceModel)
    (hBlock : Q.actualOtherEndNativeFrameMetric x = otherEndNormalCutBlock (Q.endMetric x))
    (hh : IsUnit (Q.endMetric x).det) (hSym : ∀ i j, Q.endMetric x i j = Q.endMetric x j i) :
    let G := Q.actualOtherEndNativeFrameMetric x
    let F := Q.actualOtherEndNativeKillingSkewMatrix x
    let H := Tod4.physicalPointDual G F s
    let k : Ix4 → ℝ := Fin.cases 1 (fun i => v i)
    let m : Ix4 → ℝ := Fin.cases 1 (fun i => w i)
    (∀ j, ∑ i, k i*F i j = a*(∑ i, k i*G i j)) →
    (∀ j, ∑ i, m i*F i j = (-a)*(∑ i, m i*G i j)) →
    (∀ j, ∑ i, k i*H i j = b*(∑ i, k i*G i j)) →
    (∀ j, ∑ i, m i*H i j = (-b)*(∑ i, m i*G i j)) →
    endMatrixPair (Q.endMetric x) (Q.otherEndNativeRealRaisedField s false x) w = -a ∧
    endMatrixPair (Q.endMetric x) (Q.otherEndNativeRealRaisedField s true x) w = -b := by
  dsimp only [OriginalKIDEndContext.otherEndNativeRealRaisedField]
  rw [hBlock]
  intro hv hw hdv hdw
  have hP := other_end_actual_original_and_dual_raised_time_rows_pay_same_inward_pressures
    (Q.endMetric x) (Q.actualOtherEndNativeKillingSkewMatrix x) s a b hh hSym
    (Q.actual_other_end_native_Killing_matrix_is_alternating x) (fun i => v i) (fun i => w i) hv hw hdv hdw
  have hSort (u : Ix3 → ℝ) :
      endMatrixPair (Q.endMetric x) (WithLp.toLp 2 u) w =
        ∑ i : Ix3, ∑ j : Ix3, u i * w j * Q.endMetric x i j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change Q.endMetric x i j*u i*w j = u i*w j*Q.endMetric x i j
    ring
  exact ⟨(hSort _).trans hP.2.1,(hSort _).trans hP.2.2.2⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_both_corner_eigenvalues_match_signed_same_normal_pairings
