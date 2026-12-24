import TOD2_FORWARD_KN_ACTUAL_THE_MOVING_FRAME_OF_THE_TRUE_LOCAL_ELECTROVAC_REPRESENTATIVE_HAS_VERTICAL_COMMUTATOR_EXACTLY_THE_NATIVE_CANONICAL_CURVA_HA2CF3A721A_M96
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 StationaryRicci StationaryRotation StationaryTransform
open scoped Topology ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem kn_actual_the_original_time_independence_of_a_true_vertical_shear_eliminates_all_its_quadratic_bracket_terms_at_every_event_without_setting_its_values_to_zero (b:E→V4) (x:E) (reg:∀i,DifferentiableAt ℝ (fun z=>b z i) x)
    (station:∀i,chartPartial (fun z=>b z i) x 0=0):
    let e:=knActualShiftedHorizontalBasis b
    (∀i,DifferentiableAt ℝ (e i) x) ∧
    (∀i,chartTrueFieldBracket (fun _=>eAxis 0) (e i) x=0) ∧
    ∀i j,chartTrueFieldBracket (e i) (e j) x=realExteriorChart b x i j • eAxis 0:=by
  intro e
  let L:ℝ→L[ℝ]E:=(ContinuousLinearMap.id ℝ ℝ).smulRight (eAxis 0)
  have diff(i:Ix4):HasFDerivAt (e i) (L.comp (fderiv ℝ (fun z=>b z i) x)) x:=by
    have hr:=(hasFDerivAt_const (𝕜:=ℝ) (eAxis i) x).add (L.hasFDerivAt.comp x (reg i).hasFDerivAt)
    have chart:e i=(fun _:E=>eAxis i)+(L ∘ fun z:E=>b z i):=by funext z;rfl
    rw [chart]
    simpa only [zero_add] using hr
  refine ⟨fun i=>(diff i).differentiableAt,?_,?_⟩
  · intro i
    rw [chartTrueFieldBracket,(diff i).fderiv,(hasFDerivAt_const (𝕜:=ℝ) (eAxis 0) x).fderiv]
    change (chartPartial (fun z=>b z i) x 0) • eAxis 0-0=0
    rw [station,zero_smul,sub_zero]
  · intro i j
    have read(i j:Ix4):fderiv ℝ (fun z=>b z j) x (e i x)=chartPartial (fun z=>b z j) x i:=by
      change fderiv ℝ (fun z=>b z j) x (eAxis i+(b x i) • eAxis 0)=_
      rw [map_add,map_smul]
      change chartPartial (fun z=>b z j) x i+(b x i)*(chartPartial (fun z=>b z j) x 0)=_
      rw [station,mul_zero,add_zero]
    rw [chartTrueFieldBracket,(diff j).fderiv,(diff i).fderiv]
    change (fderiv ℝ (fun z=>b z j) x (e i x)) • eAxis 0-
      (fderiv ℝ (fun z=>b z i) x (e j x)) • eAxis 0=_
    rw [read,read]
    exact (sub_smul _ _ _).symm
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_time_independence_of_a_true_vertical_shear_eliminates_all_its_quadratic_bracket_terms_at_every_event_without_setting_its_values_to_zero
