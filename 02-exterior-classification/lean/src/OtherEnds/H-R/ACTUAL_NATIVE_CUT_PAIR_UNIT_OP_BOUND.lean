import TOD6_OTHER_END_ACTUAL_CUT_BILINEAR_SAME_POINT_READ
import TOD6_OTHER_END_ACTUAL_NATIVE_BLOCK_INV_SYMM_AND_METRIC_READ
open Set Filter Function
open scoped Topology Manifold Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The curried metric used by the local root IFT is only the genuine
pointwise original spatial metric. No derivative into an operator
space is needed for its far-end bounds. -/
def otherEndNativeCutPair (h : Matrix Ix3 Ix3 ℝ) : SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ where
  toFun v := (otherEndCutBilinearWritten h v).toLinearMap
  map_add' := by
    intro a b
    ext y
    exact congrArg (fun l : SpaceModel →L[ℝ] ℝ => l y) (map_add (otherEndCutBilinearWritten h) a b)
  map_smul' := by
    intro c v
    ext y
    exact congrArg (fun l : SpaceModel →L[ℝ] ℝ => l y) (map_smul (otherEndCutBilinearWritten h) c v)

theorem other_end_actual_native_cut_pair_reads_same_matrix
    (h : Matrix Ix3 Ix3 ℝ) (v w : SpaceModel) :
    otherEndNativeCutPair h v w = endMatrixPair h v w :=
  other_end_actual_cut_bilinear_written_reads_matrix _ _ _

theorem OriginalKIDEndContext.other_end_actual_native_cut_pair_all_far_unit_op_bound
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∃ C > 0, ∀ x : SpaceModel, R < ‖x‖ →
      let F := otherEndNativeCutPair (Q.endMetric x)
      (∀ u v, F u v = F v u) ∧ (∀ n, F n n = 1 → ∀ w, |F w n| ≤ C*‖w‖) := by
  obtain ⟨R,hR,hPhys⟩ := Q.other_end_actual_native_block_symm_inv_and_metric_read
  obtain ⟨r,_,C,hC,hOp⟩ := Q.raw.other_end_actual_remote_cut_unit_pair_op_bound Q.selectedEnd
  refine ⟨max R r,hR.trans (le_max_left _ _),C,hC,?_⟩
  intro x hx F
  obtain ⟨_,_,_,hM⟩ := hPhys x ((le_max_left R r).trans_lt hx)
  have hEq (u v : SpaceModel) : F u v = Q.raw.otherEndActualCutBilinear Q.selectedEnd x u v :=
    (other_end_actual_native_cut_pair_reads_same_matrix _ _ _).trans (hM u v)
  refine ⟨?_,?_⟩
  · intro u v
    rw [hEq,hEq]
    exact actualMetric_symmetry Q.raw.g Q.raw.lorentz (Q.selectedEnd.ι x) _ _
  · intro n hn w
    rw [hEq] at hn ⊢
    exact hOp x ((le_max_right R r).trans_lt hx) n w hn

end
end EMClassification
#print axioms EMClassification.other_end_actual_native_cut_pair_reads_same_matrix
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_cut_pair_all_far_unit_op_bound

