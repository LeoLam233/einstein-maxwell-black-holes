import TOD4_HORIZONTAL_MAXWELL_MOVING_EXTERIOR_R4
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_VERTICAL_SHEAR_OF_A_POINT_MATCHED_ELECTROVAC_REPRESENTATIVE_HAS_ITS_ACTUAL_LIE_BRACKET_EXACTLY_EQUAL_TO_THE_EX_H55AAD5EE39_M95
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 StationaryTransform StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem kn_actual_the_spatial_exterior_derivative_of_the_actual_nonintegrable_horizontal_read_of_one_closed_physical_spacetime_two_form_has_exactly_the_three_vertical_curvature_times_time_contraction_terms
    (F H:Cov2) (b:E→V4) (x:E) (Q:FourMatrix)
    (reg:∀i:Ix4,DifferentiableAt ℝ (knActualShiftedHorizontalBasis b i) x)
    (fr:∀i:Ix4,knActualShiftedHorizontalBasis b i x=eAxis i)
    (br:∀i j,chartTrueFieldBracket (knActualShiftedHorizontalBasis b i) (knActualShiftedHorizontalBasis b j) x=Q i j • knActualShiftedHorizontalBasis b 0 x)
    (field:∀i j,(fun z=>chartB F z (knActualShiftedHorizontalBasis b i z) (knActualShiftedHorizontalBasis b j z))=ᶠ[𝓝 x](fun z=>H z i j))
    (fd:DifferentiableAt ℝ (chartB F) x) (sk:∀u v,chartB F x u v= -chartB F x v u)
    (closed:∀i j k,exteriorDerivative F x i j k=0)
    (i j k:Ix4):
    exteriorDerivative H x i j k=Q i j*F x 0 k+Q j k*F x 0 i+Q k i*F x 0 j:=by
  let e:=knActualShiftedHorizontalBasis b
  have move:=actualMovingTwo_closed_cyclic F x (e i) (e j) (e k) fd (reg i) (reg j) (reg k) closed sk
  have derivative(a d l:Ix4):chartFieldPairDeriv F (e a) (e d) (e l) x=chartPartial (fun z=>H z d l) x a:=by
    unfold chartFieldPairDeriv
    rw [(field d l).fderiv_eq]
    exact congrArg (fderiv ℝ (fun z=>H z d l) x) (fr a)
  have value(a d l:Ix4):chartB F x (chartTrueFieldBracket (e a) (e d) x) (e l x)=Q a d*F x 0 l:=by
    have b0:e 0 x=eAxis 0:=fr 0
    have bl:e l x=eAxis l:=fr l
    rw [show chartTrueFieldBracket (e a) (e d) x=Q a d • e 0 x from br a d,b0,bl]
    rw [(chartB F x).map_smul]
    change Q a d*chartB F x (eAxis 0) (eAxis l)=_
    rw [chartB_axes]
  rw [derivative,derivative,derivative,value,value,value] at move
  exact move

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_spatial_exterior_derivative_of_the_actual_nonintegrable_horizontal_read_of_one_closed_physical_spacetime_two_form_has_exactly_the_three_vertical_curvature_times_time_contraction_terms
