import TOD6_OTHER_END_ACTUAL_NATIVE_KID_SKEW_MATRIX_LIMIT_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_KID_FRAME_METRIC_BLOCK
import TOD6_OTHER_END_ACTUAL_NATIVE_KILLING_PAIR_READS_NORMALIZED_NULL_R5

open Set Filter Function
open scoped Topology Manifold BigOperators
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def OriginalKIDEndContext.otherEndActualNativeFrameSum
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x : SpaceModel) (u : Ix4 → ℝ) :
    TVec (Q.selectedEnd.ι x) :=
  ∑ i : Ix4, u i • Q.normOriginalGlobalCutFrame x i

/-- Finite-coefficient changes of basis are evaluated in the very same
original metric and same original Killing two-form. -/
theorem OriginalKIDEndContext.other_end_actual_native_matrix_reads_physically_summed_frames
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x : SpaceModel) (u v : Ix4 → ℝ) :
    let p := Q.selectedEnd.ι x
    let U := Q.otherEndActualNativeFrameSum x u
    let V := Q.otherEndActualNativeFrameSum x v
    let F : ActualCovector M := fun y => Q.raw.g y (Q.raw.T y)
    Q.raw.g p U V = (∑ i, ∑ j, u i*v j*Q.actualOtherEndNativeFrameMetric x i j) ∧
      actualExteriorOne F p U V / 2 =
        (∑ i, ∑ j, u i*v j*Q.actualOtherEndNativeKillingSkewMatrix x i j) := by
  intro p U V F
  let e := Q.normOriginalGlobalCutFrame x
  have sumRead (B : TVec p →L[ℝ] TVec p →L[ℝ] ℝ) :
      B U V = ∑ i : Ix4, ∑ j : Ix4, u i*v j*B (e i) (e j) := by
    change B (∑ i, u i • e i) (∑ j, v j • e j) = _
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  constructor
  · exact sumRead (Q.raw.g p)
  · rw [sumRead,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    change u i*v j*actualExteriorOne F p (e i) (e j)/2 =
      u i*v j*(actualExteriorOne F p (e i) (e j)/2)
    ring

theorem OriginalKIDEndContext.other_end_actual_native_normalized_null_sum_exact
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (x v : SpaceModel) :
    Q.otherEndActualNativeFrameSum x (Fin.cases 1 (fun j : Ix3 => v j)) =
      Q.selectedEnd.normal x + mfderiv CutModel STModel Q.selectedEnd.ι x v := by
  unfold OriginalKIDEndContext.otherEndActualNativeFrameSum
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,one_smul]
  let J : SpaceModel →L[ℝ] TVec (Q.selectedEnd.ι x) := mfderiv CutModel STModel Q.selectedEnd.ι x
  change Q.selectedEnd.normal x + (∑ i : Ix3, v i • J (endUnitAxis i)) =
    Q.selectedEnd.normal x + J v
  congr 1
  -- The finite sum is transported by the exact same original differential.
  simpa only [map_sum,map_smul] using congrArg J (sum_smul_endUnitAxis v)

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_matrix_reads_physically_summed_frames
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_normalized_null_sum_exact