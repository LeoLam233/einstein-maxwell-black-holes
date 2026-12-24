import TOD2_FORWARD_KN_ACTUAL_THE_LOCAL_TRUE_ELECTROVAC_PRIMITIVE_AND_THE_PRESCRIBED_NATIVE_SECTION_HAVE_IDENTICAL_FOUR_BY_FOUR_METRIC_GERMS_IN_THE_A_HFEE4BCF651_M93
import TOD4_HORIZONTAL_AMBIENT_KOSZUL_R2
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryRicci StationaryTransform ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem kn_actual_at_a_true_point_matched_event_the_four_vertical_shear_fields_differentiate_to_the_four_real_scalar_partials_and_their_actual_Lie_bracket_is_the_antisymmetric_covector_jet_in_the_original_time_direction
    (b:E→V4) (x:E) (null:b x=0) (reg:∀i,DifferentiableAt ℝ (fun z=>b z i) x):
    let e:=knActualShiftedHorizontalBasis b
    (∀i,DifferentiableAt ℝ (e i) x) ∧ (∀i,e i x=eAxis i) ∧
    ∀i j,chartTrueFieldBracket (e i) (e j) x=realExteriorChart b x i j • e 0 x:=by
  intro e
  let L:ℝ→L[ℝ]E:=(ContinuousLinearMap.id ℝ ℝ).smulRight (eAxis 0)
  have base(i:Ix4):e i x=eAxis i:=by
    change eAxis i+(b x i) • eAxis 0=eAxis i
    rw [null];simp
  have diff(i:Ix4):HasFDerivAt (e i) (L.comp (fderiv ℝ (fun z=>b z i) x)) x:=by
    have add:=((hasFDerivAt_const (𝕜:=ℝ) (eAxis i) x).add (L.hasFDerivAt.comp x (reg i).hasFDerivAt))
    have eq:e i=(fun _:E=>eAxis i)+(L ∘ fun z:E=>b z i):=by
      funext z
      change eAxis i+b z i • eAxis 0=eAxis i+L (b z i)
      rfl
    rw [eq]
    simpa only [zero_add] using add
  refine ⟨fun i=>(diff i).differentiableAt,base,?_⟩
  intro i j
  rw [chartTrueFieldBracket,(diff j).fderiv,(diff i).fderiv,base,base,base]
  change (chartPartial (fun z=>b z j) x i) • eAxis 0-(chartPartial (fun z=>b z i) x j) • eAxis 0=(chartPartial (fun z=>b z j) x i-chartPartial (fun z=>b z i) x j) • eAxis 0
  exact (sub_smul _ _ _).symm

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_at_a_true_point_matched_event_the_four_vertical_shear_fields_differentiate_to_the_four_real_scalar_partials_and_their_actual_Lie_bracket_is_the_antisymmetric_covector_jet_in_the_original_time_direction
