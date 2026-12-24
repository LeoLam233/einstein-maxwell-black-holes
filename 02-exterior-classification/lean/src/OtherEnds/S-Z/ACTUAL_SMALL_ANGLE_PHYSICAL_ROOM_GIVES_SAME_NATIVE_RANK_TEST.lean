import TOD6_OTHER_END_ACTUAL_COMPLETE_CORNER_STATE_WITH_SAME_SIGNED_FIELDS_AND_HESSIANS_R2
import TOD6_OTHER_END_ACTUAL_COALESCING_SIGNED_SHEETS_PRODUCE_THE_ORIGINAL_TRANSVERSE_TEST
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


theorem OriginalKIDEndContext.other_end_actual_small_angle_room_supplies_the_same_transverse_test_for_both_original_constraints
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R < ‖B.c.x‖ →
      Q.raw.otherEndActualCutBilinear Q.selectedEnd B.c.x (B.c.v-B.c.w) (B.c.v-B.c.w) < 1 →
      ∃ u w : SpaceModel, fderiv ℝ B.f B.c.x u=1 ∧ fderiv ℝ B.g B.c.x u=0 ∧
        fderiv ℝ B.g B.c.x w=1 := by
  obtain ⟨R,hR,hFloor⟩ := Q.raw.other_end_arbitrary_metricFloor Q.selectedEnd
  refine ⟨R,hR,?_⟩
  intro x₀ s B hX hSmall
  let x := B.c.x
  let v := B.c.v
  let w := B.c.w
  let h := Q.raw.otherEndActualCutBilinear Q.selectedEnd x
  have hRead (a b : SpaceModel) := Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric Q.selectedEnd x a b
  have hSym (a b : SpaceModel) : h a b = h b a := by
    change Q.raw.otherEndActualCutBilinear Q.selectedEnd x a b = _
    rw [hRead a b,actualMetric_symmetry Q.raw.g Q.raw.lorentz,←hRead b a]
  have hv : h v v = 1 := (hRead v v).trans B.c.data.1
  have hw : h w w = 1 := (hRead w w).trans B.c.data.2.1
  have hn : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr B.c.data.2.2.1)
  have hLo : 0 < h (v-w) (v-w) := by
    rw [show h (v-w) (v-w) = _ from hRead (v-w) (v-w)]
    exact (mul_pos (by norm_num : (0:ℝ)<1/2) (sq_pos_of_pos hn)).trans_le (hFloor x hX (v-w))
  exact other_end_actual_same_coalescing_signed_sheets_give_true_transverse_test
    h hSym x v w B.κ B.μ B.κ_pos B.μ_pos hv hw hLo hSmall B.f B.g B.f_smooth B.g_smooth
    B.f_row B.g_row

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_small_angle_room_supplies_the_same_transverse_test_for_both_original_constraints
