import TOD6_OTHER_END_ACTUAL_SAME_CUT_TWO_SIGNED_PRESSURES_COMPATIBLE_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_PRESSURE_DERIVATIVES_TRUE_SHEET_R7
import TOD6_OTHER_END_ACTUAL_EVERY_FAR_BOUNDARY_SIGNED_CUT_ROOM_R4
import TOD6_OTHER_END_ACTUAL_REVERSED_TEST_SAME_TANGENT_PRICE_R2
open Set Filter Function
open scoped Topology Manifold ContDiff Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- One genuine deadline and one bound work for the two actual signed
constraints in every far original room, and for either sign of the
same physical test field. -/
theorem OriginalKIDEndContext.other_end_actual_pressure_dual_signs_pay_both_same_room_jets
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) (s : ℝ) (dual : Bool) :
    ∃ R ≥ Q.selectedEnd.R₀, ∃ C > 0, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      ∀ D : OtherEndActualSignedCutRoom Q x l, ∀ neg : Bool,
      let I := fun u => (Q.endMetric u)⁻¹
      let U := fun u => if neg then -(Q.otherEndNativeRealRaisedField s dual u)
        else Q.otherEndNativeRealRaisedField s dual u
      ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I D.f U) x ∧
      ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I D.g U) x ∧
      (∀ w, fderiv ℝ D.f x w = 0 →
        |fderiv ℝ (otherEndWrittenInwardPairing I D.f U) x w| ≤ C*‖x‖^(-1-Q.selectedEnd.exponent)*‖w‖) ∧
      ∀ w, fderiv ℝ D.g x w = 0 →
        |fderiv ℝ (otherEndWrittenInwardPairing I D.g U) x w| ≤ C*‖x‖^(-1-Q.selectedEnd.exponent)*‖w‖ := by
  obtain ⟨R,hR,C,hC,hD⟩ := Q.other_end_actual_native_pressure_derivatives_of_true_signed_sheet s dual
  refine ⟨R,(Q.beyond_original_radius.le.trans (le_max_left _ _)).trans hR,C,hC,?_⟩
  intro x hx l D neg I U
  have hNF : fderiv ℝ D.f x ≠ 0 := by
    intro h
    have hF := D.f_row D.v
    rw [D.v_unit,mul_one,h,_root_.zero_apply] at hF
    exact D.c_pos.ne' hF.symm
  have hNG : fderiv ℝ D.g x ≠ 0 := by
    intro h
    have hG := D.g_row D.w
    rw [D.w_unit,mul_one,h,_root_.zero_apply] at hG
    exact D.d_pos.ne' hG.symm
  obtain ⟨hf,hF⟩ := hD x hx D.f D.n (D.f_smooth.of_le (by simp)) hNF D.f_length.symm D.f_Hessian
  obtain ⟨hg,hG⟩ := hD x hx D.g D.m (D.g_smooth.of_le (by simp)) hNG D.g_length.symm D.g_Hessian
  cases neg
  · exact ⟨hf,hg,hF,hG⟩
  · obtain ⟨hf',hF'⟩ := other_end_actual_reversed_test_pressure_keeps_same_tangent_price I D.f
      (Q.otherEndNativeRealRaisedField s dual) x _ hf hF
    obtain ⟨hg',hG'⟩ := other_end_actual_reversed_test_pressure_keeps_same_tangent_price I D.g
      (Q.otherEndNativeRealRaisedField s dual) x _ hg hG
    exact ⟨hf',hg',hF',hG'⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_pressure_dual_signs_pay_both_same_room_jets
