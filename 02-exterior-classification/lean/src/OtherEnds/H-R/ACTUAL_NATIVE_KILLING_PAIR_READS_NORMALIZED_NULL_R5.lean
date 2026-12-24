import TOD2_ANY_END_KID_ACTUAL_NORMAL_AND_RAISED_SHIFT_R3
import TOD6_OTHER_END_ACTUAL_FAR_NATIVE_NULL_HAS_SAME_NORMAL_AND_SHIFT_R3
open Set Filter Function
open scoped Topology Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The native lower Killing value is paired with the coordinates of
the same physical normalized null. No Euclidean reinterpretation of
the lower rows is made before taking a limit. -/
theorem OriginalKIDEndContext.other_end_actual_native_killing_pair_reads_normalized_null
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x v : SpaceModel) :
    (∑ i : Ix4, Q.normOriginalKIDValueVec x i * Fin.cases 1 (fun j : Ix3 => v j) i) =
      Q.raw.g (Q.selectedEnd.ι x) (Q.raw.T (Q.selectedEnd.ι x))
        (Q.selectedEnd.normal x + mfderiv CutModel STModel Q.selectedEnd.ι x v) := by
  let B : SpaceTimeModel →L[ℝ] ℝ := Q.raw.g (Q.selectedEnd.ι x) (Q.raw.T (Q.selectedEnd.ι x))
  let J : SpaceModel →L[ℝ] SpaceTimeModel := mfderiv CutModel STModel Q.selectedEnd.ι x
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,mul_one]
  let n : SpaceTimeModel := Q.selectedEnd.normal x
  let W : SpaceModel →L[ℝ] ℝ := B.comp J
  change B n + ∑ i : Ix3, W (endUnitAxis i) * v i = B (n + J v)
  have hv := congrArg W (sum_smul_endUnitAxis v)
  rw [map_sum] at hv
  simp only [map_smul,smul_eq_mul] at hv
  rw [map_add]
  congr 1
  change (∑ i : Ix3, W (endUnitAxis i)*v i) = W v
  simpa only [mul_comm (W (endUnitAxis _))] using hv

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_killing_pair_reads_normalized_null