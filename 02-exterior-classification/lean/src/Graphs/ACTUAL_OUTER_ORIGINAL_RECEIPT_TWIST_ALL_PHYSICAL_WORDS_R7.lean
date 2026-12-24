import TOD4_GRAPH_ACTUAL_OUTER_SAME_CORRECTED_HARMONIC_TWIST_DIFFERENTIAL_FULL_LOG_WORDS_R5
import integration_tod3.RestActualOriginalReceiptErnst

open Set Filter Function Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 1300000 in
/-- The actual original corrected twist, transported onto the same
harmonic physical receipt, has its full native C30R logarithmic
remainder. Its additive gauge is the original one, not a new
primitive manufactured by inspecting prescribed coefficients. -/
theorem actualOuter_original_receipt_same_normalized_twist_has_all_log_words
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ) :
    let ψ := restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    ∀ I : List Ix3,restActualOrdinaryLogRate
      (restTrueCartesianIterated I (fun x=>ψ (restTimeWrittenSlice τ x))) (I.length+2) := by
  intro ψ
  let C := D.A.toPhysicalChart
  let Ψ := fun x=>ψ (restTimeWrittenSlice τ x)
  let w := fun (i : Ix3) (x : SpaceModel)=>restActualWrittenCorrectedTwist C.metric C.electric C.magnetic C.orientation
    (restTimeWrittenSlice τ x) i.succ
  let T := max D.productRadius 1
  have F : restActualOrdinaryLogRate Ψ 2 := by
    obtain ⟨R,B,B0,K⟩ := rest_mass_actual_original_receipt_uniform_twist_log_far H τ D
    refine ⟨max R 1,B,B0,fun x X=>?_⟩
    have R1 : 1≤‖x‖ := ((le_max_right _ _).trans_lt X).le
    have r0 : 0<‖x‖ := zero_lt_one.trans_le R1
    have L : 0≤Real.log ‖x‖ := Real.log_nonneg R1
    refine (K x ((le_max_left _ _).trans_lt X).le).trans
      (mul_le_mul_of_nonneg_left ?_ B0)
    unfold restActualTwistRadialPrimitive
    have sq : 0<‖x‖^2 := sq_pos_of_pos r0
    rw [mul_comm (4:ℝ)]
    calc
      _=( (2*Real.log ‖x‖+3)/4)/‖x‖^2 := by rw [div_div]; ring
      _≤_ := div_le_div_of_nonneg_right (by linarith only [L]) sq.le
  have E (i : Ix3) : EqOn (graphDir (endUnitAxis i) Ψ) (w i) (restActualExteriorOpen T) := by
    intro x X
    let z := restTimeWrittenSlice τ x
    obtain ⟨Hv,fr,floor,_⟩ := D.simultaneousCut x ((le_max_left D.productRadius 1).trans_lt (show T<‖x‖ from X))
    have Hψ := rest_mass_actual_original_receipt_twist_derivative_same_harmonic_field H τ D z Hv fr floor
    rw [rest_actual_on_same_slice_spatial_derivative ψ τ x Hψ.differentiableAt i]
    change chartPartial ψ z i.succ=w i x
    rw [chartPartial,Hψ.fderiv,chartB_axes,
      ←rest_mass_actual_written_twist_is_corrected_Komar_time_row C z Hv]
  exact actualOuter_same_normalized_twist_all_words_from_own_signed_differential T Ψ w F E
    (actualOuter_same_critical_chart_corrected_twist_native_full_log_words D.critical D.cutDomain)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_original_receipt_same_normalized_twist_has_all_log_words

