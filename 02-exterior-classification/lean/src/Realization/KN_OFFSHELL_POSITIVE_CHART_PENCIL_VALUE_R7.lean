import TOD2_REALIZATION_KN_OFFSHELL_ACTUAL_WRITTEN_PENCIL_CLOSED_R9

/-! The actual exterior of the written potential is the precise
paper form in the positive q=-cosθ chart. In particular, the angular
term has +i dq∧ξ, not the reversed sign from an x chart. -/
namespace EMClassification.KNConverse
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
noncomputable section
set_option autoImplicit false

theorem kn_actual_written_eta_read_positive_angle (a:ℝ) (y:SpaceTimeModel) (i:KIx) :
    knWrittenEta a i y=knEta a (-axisRead 2 y) i := by
  unfold knWrittenEta knEta
  rw [(kn_actual_written_angular_X_read_and_dSlot y i).1]
  push_cast
  rfl

theorem kn_actual_positive_chart_pencil_read_exact
    (a:ℝ) (y:SpaceTimeModel) (hr:0<axisRead 1 y) (i j:KIx) :
    actualKNWrittenPencil a y i j=(knWrittenComplexU a y)^2*
      (knWedge (knCot 1) (knEta a (-axisRead 2 y)) i j+
        Complex.I*knWedge (knCot 2) (knXi (axisRead 1 y) a) i j) := by
  let r := axisRead 1 y
  let x := -axisRead 2 y
  let U := knWrittenComplexU a y
  have U0 : U=knNormalizedComplexInv r a x :=
    kn_actual_written_positive_oriented_U_read a y
  have K := kn_offshell_original_complex_potential_identity r a x hr
  change 2*(a:ℂ)*(x:ℂ)*knNormalizedComplexInv r a x+Complex.I=
    Complex.I*knSigmaC r a x*(knNormalizedComplexInv r a x)^2 at K
  rw [←U0] at K
  have W : knWrittenAngularX y=(x:ℂ) := (kn_actual_written_angular_X_read_and_dSlot y 0).1
  have X (k:KIx) : knXi r a k=knSigmaC r a x*knCot 3 k-(a:ℂ)*knEta a x k :=
    eq_sub_of_add_eq (kn_offshell_original_eta_xi_read_same_sigma r a x k)
  unfold actualKNWrittenPencil dOne dChartOne
  rw [kn_actual_written_potential_first_jet a y hr,kn_actual_written_potential_first_jet a y hr,
    kn_actual_written_eta_read_positive_angle,kn_actual_written_eta_read_positive_angle,W]
  change _=U^2*(knWedge (knCot 1) (knEta a x) i j+Complex.I*knWedge (knCot 2) (knXi r a) i j)
  rw [K]
  unfold knWedge
  rw [X i,X j]
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_written_eta_read_positive_angle
#print axioms EMClassification.KNConverse.kn_actual_positive_chart_pencil_read_exact
