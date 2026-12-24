import TOD2_FORWARD_KN_ACTUAL_THE_GENUINE_KILLING_EXTERIOR_OF_THE_CANONICAL_SECTION_DIFFERS_FROM_THE_LOCAL_ELECTROVAC_KILLING_EXTERIOR_BY_EXACTLY_ITS_TRUE_STATIONARY_SQUARE_TIMES_THE_VERTICAL_TWO_FORM_M94
import TOD4_HORIZONTAL_AMBIENT_KOSZUL_R2
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic StationaryRicci StationaryTransform ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem kn_actual_the_commutator_of_any_stationary_vertical_shear_basis_is_its_own_real_exterior_times_the_true_time_axis_at_every_event_without_pointwise_gauge_matching
    (b:E→V4) (x:E) (reg:∀i,DifferentiableAt ℝ (fun z=>b z i) x)
    (dt:∀i,chartPartial (fun z=>b z i) x 0=0):
    let e:=knActualShiftedHorizontalBasis b
    (∀i,DifferentiableAt ℝ (e i) x) ∧ ∀i j,chartTrueFieldBracket (e i) (e j) x=realExteriorChart b x i j • eAxis 0:=by
  intro e
  let L:ℝ→L[ℝ]E:=(ContinuousLinearMap.id ℝ ℝ).smulRight (eAxis 0)
  have der(i:Ix4):HasFDerivAt (e i) (L.comp (fderiv ℝ (fun z=>b z i) x)) x:=by
    have eq:e i=(fun _:E=>eAxis i)+(L ∘ fun z:E=>b z i):=by
      funext z
      change eAxis i+b z i • eAxis 0=eAxis i+L (b z i)
      rfl
    rw [eq]
    have add:=((hasFDerivAt_const (𝕜:=ℝ) (eAxis i) x).add (L.hasFDerivAt.comp x (reg i).hasFDerivAt))
    simpa only [zero_add] using add
  refine ⟨fun i=>(der i).differentiableAt,?_⟩
  intro i j
  have slot(a k:Ix4):fderiv ℝ (fun z=>b z k) x (e a x)=chartPartial (fun z=>b z k) x a:=by
    change fderiv ℝ (fun z=>b z k) x (eAxis a+b x a • eAxis 0)=_
    rw [map_add,map_smul,show fderiv ℝ (fun z=>b z k) x (eAxis 0)=0 from dt k,smul_zero,add_zero]
    rfl
  rw [chartTrueFieldBracket,(der j).fderiv,(der i).fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,slot,slot]
  change chartPartial (fun z=>b z j) x i • eAxis 0-chartPartial (fun z=>b z i) x j • eAxis 0=(chartPartial (fun z=>b z j) x i-chartPartial (fun z=>b z i) x j) • eAxis 0
  exact (sub_smul _ _ _).symm

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_commutator_of_any_stationary_vertical_shear_basis_is_its_own_real_exterior_times_the_true_time_axis_at_every_event_without_pointwise_gauge_matching
