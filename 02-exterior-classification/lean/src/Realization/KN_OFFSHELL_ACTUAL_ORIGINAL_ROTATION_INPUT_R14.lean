import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_PENCIL_REGULAR_AND_EQUATIONS_R6
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_PENCIL_SELF_DUAL_R11
import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_CORRECTED_KILLING_INPUT_R13

/-! Construct the true off-shell C30R input from the normalized
original Kerr–Newman chart and its actual physical two-form.
No assumption of the original Einstein equation is part of this input. -/
namespace EMClassification.KNConverse
open Set Filter Function Tod4
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open EMClassification.Tod3.StationaryRicci
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_original_produces_actual_offshell_rotation_chart
    (P:Parameters) (M1:P.M=1) :
    ActualOffShellRotationChart (actualKNPositiveOrientationBox (outer P))
      (actualKNWrittenMetric P) (actualKNWrittenErnst P) (actualKNWrittenPhi P)
      (actualKNWrittenEM P) (actualKNWrittenCorrected P) := by
  let O := actualKNPositiveOrientationBox (outer P)
  obtain ⟨Oo,Co⟩ := kn_off_axis_actual_box_open_and_convex (outer P)
  have U (z:SpaceTimeModel) (hz:z∈O) : ContDiffAt ℝ ∞ (knWrittenComplexU P.spin) z :=
    kn_actual_written_U_smooth_positive_radius P.spin z
      (kn_offshell_actual_written_exterior_positivity P z hz).1
  have F (z:SpaceTimeModel) (hz:z∈O) (q:ℂ) (i j:KIx) :
      ContDiffAt ℝ ∞ (fun y=>scaleForm q (actualKNWrittenPencil P.spin y) i j) z :=
    contDiffAt_const.mul (kn_actual_original_pencil_is_smooth P z hz i j)
  refine {
    ernst := {
      isOpen := Oo
      convex := Co
      anchor := kn_off_axis_actual_box_has_time_zero_base (outer P)
      project := kn_off_axis_actual_box_project_stationary_time (outer P)
      ernstSmooth := ?_
      Hsmooth := fun i j z hz=>(F z hz (-2) i j).contDiffWithinAt
      ernstStationary := ?_
      Hstationary := ?_
      frame := fun z hz=>(kn_offshell_actual_written_metric_lorentz P z hz).2
      Hskew := fun z hz=>(kn_actual_original_ernst_maxwell_alternating_and_closed P z hz).1
      Hdual := fun z hz=>(kn_offshell_actual_Ernst_and_EM_self_dual P z hz).1
      Hclosed := fun z hz=>(kn_actual_original_ernst_maxwell_alternating_and_closed P z hz).2.2.1
      Hcontract := fun z hz=>(kn_actual_original_ernst_maxwell_same_stationary_contractions P z hz).1
    }
    gSmooth := kn_offshell_actual_written_metric_smooth P
    gStationary := kn_offshell_actual_written_metric_stationary P
    gSymm := kn_offshell_actual_written_metric_symm P
    gNeg := fun z hz=>(kn_offshell_actual_written_metric_lorentz P z hz).1
    phiSmooth := ?_
    FSmooth := fun i j z hz=>(F z hz P.charge i j).contDiffWithinAt
    Fskew := fun z hz=>(kn_actual_original_ernst_maxwell_alternating_and_closed P z hz).2.1
    Fdual := fun z hz=>(kn_offshell_actual_Ernst_and_EM_self_dual P z hz).2
    Fclosed := fun z hz=>(kn_actual_original_ernst_maxwell_alternating_and_closed P z hz).2.2.2
    Fcontract := fun z hz=>(kn_actual_original_ernst_maxwell_same_stationary_contractions P z hz).2
    fErnst := kn_actual_written_stationary_norm_is_original_Ernst P M1
    correctedKilling := kn_actual_offshell_corrected_Killing_is_original P M1
  }
  · intro z hz
    exact (contDiffAt_const.sub (contDiffAt_const.mul (U z hz))).contDiffWithinAt
  · intro t z hz hzt
    unfold actualKNWrittenErnst
    rw [kn_actual_written_U_is_stationary_on_original_box P t z hz hzt]
  · intro i j t z hz hzt
    unfold actualKNWrittenCorrected scaleForm
    exact congrArg (fun v:ℂ=>(-2)*v) (kn_actual_original_pencil_is_stationary P i j t z hz hzt)
  · intro z hz
    exact (contDiffAt_const.mul (U z hz)).contDiffWithinAt

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_original_produces_actual_offshell_rotation_chart
