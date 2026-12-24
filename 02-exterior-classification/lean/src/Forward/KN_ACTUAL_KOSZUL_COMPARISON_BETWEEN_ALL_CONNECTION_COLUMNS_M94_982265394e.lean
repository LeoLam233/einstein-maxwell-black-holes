import TOD4_HORIZONTAL_AMBIENT_KOSZUL_R2
import integration_tod3.RecoveryActualTrueProductOrientedNormalFrame
namespace EMClassification.Tod3.Recovery
open Set Filter Tod4 RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem kn_actual_two_true_Levi_Civita_connections_in_one_common_point_matched_chart_differ_in_their_written_lowered_columns_by_exactly_the_three_vertical_bracket_Koszul_slots
    (G V:Cov2) (x:E) (gc:MetricConnectionAt G x) (vc:MetricConnectionAt V x)
    (e:Ix4→E→E) (Q:FourMatrix)
    (reg:∀a,DifferentiableAt ℝ (e a) x) (matchAt:∀a,e a x=eAxis a)
    (met:∀a b,(fun z=>chartB V z (e a z) (e b z))=ᶠ[𝓝 x](fun z=>G z a b))
    (bracket:∀a b,chartTrueFieldBracket (e a) (e b) x=Q a b • e 0 x)
    (a b j:Ix4):
    let v:=normChartNabla V (e b) x (e a x)
    let v₀:=normChartNabla G (fun _=>eAxis b) x (eAxis a)
    2*(chartB V x v (e j x)-chartB G x v₀ (eAxis j))=Q a b*G x 0 j-Q b j*G x 0 a+Q j a*G x 0 b:=by
  intro v v₀
  let s:=fun k:Ix4=>fun _:E=>eAxis k
  have act:=actualAmbientKoszul_in_moving_fields V x vc (e a) (e b) (e j) (reg a) (reg b) (reg j)
  have flat:=actualAmbientKoszul_in_moving_fields G x gc (s a) (s b) (s j) (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _)
  have connection(i k l:Ix4):chartFieldPairDeriv V (e i) (e k) (e l) x=chartFieldPairDeriv G (s i) (s k) (s l) x:=by
    have raw:(fun z=>chartB G z (s k z) (s l z))=fun z=>G z k l:=funext (fun z=>chartB_axes G z k l)
    unfold chartFieldPairDeriv
    rw [(met k l).fderiv_eq,raw,matchAt]
  have delta(i k l:Ix4):chartB V x (chartTrueFieldBracket (e i) (e k) x) (e l x)=Q i k*G x 0 l:=by
    rw [bracket]
    rw [(chartB V x).map_smul]
    change Q i k*chartB V x (e 0 x) (e l x)=_
    exact congrArg (fun v:ℝ=>Q i k*v) (met 0 l).self_of_nhds
  have trivial(i k l:Ix4):chartB G x (chartTrueFieldBracket (s i) (s k) x) (s l x)=0:=by
    simp [chartTrueFieldBracket,s]
  rw [connection,connection,connection,delta,delta,delta] at act
  rw [trivial,trivial,trivial] at flat
  change 2*chartB V x v (e j x)=_ at act
  change 2*chartB G x v₀ (eAxis j)=_ at flat
  linarith only [act,flat]

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_two_true_Levi_Civita_connections_in_one_common_point_matched_chart_differ_in_their_written_lowered_columns_by_exactly_the_three_vertical_bracket_Koszul_slots
