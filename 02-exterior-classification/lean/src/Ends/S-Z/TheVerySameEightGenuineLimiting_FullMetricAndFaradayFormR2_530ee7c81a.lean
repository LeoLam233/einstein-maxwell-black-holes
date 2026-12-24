import C30RSeatEndsTheNormalizedDensityOfTheActualChargedHorizonGivesTheGenuineRadialChangeAndItsOriginalMetricOnAllPhysicalSpacetimeTangentColumnsR4
import C30RSeatEndsOneActualDegenerateGaussianAtlasRetainsTheLiteralEightPhysicalScreenReadersAsAngularFunctionsBeforeTakingTheTrueChargedCurrent
import C30RSeatEndsTheGaussianQuadraticTimeCoefficientAndTheDriftNormOfOneGenuineDegenerateHorizonDefineOneSmoothCandidateBalanceConstantOnItsOwnEntireOriginalAngularLabel
import TOD4_DEGENERATE_END_ACTUAL_NH_NORMALIZED_PULLBACK_R3
open Set Function Filter
open scoped ContDiff Topology Manifold BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "P" => actualNHSpacetimePhase Y

/-- The angular projection kills the two normal directions exactly. Hence
even the *derivative* appearing in a physical Maxwell slot agrees whenever
the two material points have the same angular projection. No differentiability
is lost at the edge of a chosen chart: this argument uses translation on the
entire written coordinate space, including its genuine angular-only extension. -/
theorem the_eight_true_angular_only_readers_of_the_same_gaussian_screen_have_the_same_four_dimensional_electric_derivative_at_any_two_points_with_the_same_angle
 {U:Set E}(A:ActualSmoothNHWrittenData U)(a:originalHorizonDataDependOnTheSameActualAngularPlane A)
 {z z':E}(h:chargedGaussianAngleProjection z'=chargedGaussianAngleProjection z):
 fderiv ℝ A.ψ z'=fderiv ℝ A.ψ z:=by
 let π:=chargedGaussianAngleProjection
 let d:=z'-z
 have pd:π d=0:=by change chargedGaussianAngleProjection (z'-z)=0;rw [map_sub,h,sub_self]
 have same:(fun t:E=>A.ψ (t+d))=A.ψ:=by
  funext t
  have e:π (t+d)=π t:=by rw [map_add,pd,add_zero]
  have a₁: A.ψ (t+d)=A.ψ (chargedGaussianAngleInjection (π (t+d))):=(a (t+d)).2.2.2.2.2.2.1
  have a₂: A.ψ t=A.ψ (chargedGaussianAngleInjection (π t)):=(a t).2.2.2.2.2.2.1
  exact a₁.trans ((congrArg (fun y=>A.ψ (chargedGaussianAngleInjection y)) e).trans a₂.symm)
 have z₀:z+d=z':=by dsimp [d];abel
 calc
  fderiv ℝ A.ψ z'=fderiv ℝ A.ψ (z+d):=congrArg (fun x=>fderiv ℝ A.ψ x) z₀.symm
  _=fderiv ℝ (fun t:E=>A.ψ (t+d)) z:=(fderiv_comp_add_right (𝕜:=ℝ) (f:=A.ψ) (x:=z) d).symm
  _=fderiv ℝ A.ψ z:=congrArg (fun f:E→ℝ=>fderiv ℝ f z) same

/-- A genuine charged limiting model, on its literal eight readings, is
unchanged as a covariant field under every real translation of v and every
positive boost dilation. The two scalings can be composed. -/
theorem the_same_physical_charged_gaussian_limit_preserves_each_metric_and_Faraday_component_for_a_true_time_translation_and_radial_dilation_at_the_same_angle
 {U:Set E}(A:ActualSmoothNHWrittenData U)(a:originalHorizonDataDependOnTheSameActualAngularPlane A)
 (δ:ℝ)(nd:δ≠0)(x y:E)(ang:chargedGaussianAngleProjection y=chargedGaussianAngleProjection x)(rad:axisRead 1 y=δ*axisRead 1 x)
 (i j:Ix4):
 let l:=actualNHDilationWeights δ
 l i*A.metric y i j*l j=A.metric x i j ∧ l i*A.field y i j*l j=A.field x i j:=by
 intro l
 have g(f:E→ℝ)(eq:∀z,f z=f (chargedGaussianAngleInjection (chargedGaussianAngleProjection z))):f y=f x:=
   (eq y).trans ((congrArg (fun t=>f (chargedGaussianAngleInjection t)) ang).trans (eq x).symm)
 have e₀:=g A.ellV (fun z=>(a z).1)
 have e₁:=g A.h₁ (fun z=>(a z).2.1)
 have e₂:=g A.h₂ (fun z=>(a z).2.2.1)
 have e₃:=g A.a (fun z=>(a z).2.2.2.1)
 have e₄:=g A.b (fun z=>(a z).2.2.2.2.1)
 have e₅:=g A.c (fun z=>(a z).2.2.2.2.2.1)
 have e₆:=g A.ψ (fun z=>(a z).2.2.2.2.2.2.1)
 have e₇:=g A.ζ (fun z=>(a z).2.2.2.2.2.2.2)
 have der:=the_eight_true_angular_only_readers_of_the_same_gaussian_screen_have_the_same_four_dimensional_electric_derivative_at_any_two_points_with_the_same_angle A a ang
 have de(k:Ix4):chartPartial A.ψ y k=chartPartial A.ψ x k:=DFunLike.congr_fun der (eAxis k)
 fin_cases i <;>fin_cases j <;>constructor <;>
  simp [l,actualNHDilationWeights,ActualSmoothNHWrittenData.metric,actualNHTailMetric,gncWrittenMetric,gncMetricMat,ActualSmoothNHWrittenData.field,actualNHTailMaxwellForm,e₀,e₁,e₂,e₃,e₄,e₅,e₆,e₇,de,rad,nd] <;>
  field_simp [nd] <;>ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_physical_charged_gaussian_limit_preserves_each_metric_and_Faraday_component_for_a_true_time_translation_and_radial_dilation_at_the_same_angle
