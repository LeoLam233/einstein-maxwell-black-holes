import C30RTod6TheOnePuncturedComparisonLimitInEveryTrueSharpMetricReadsItsOwnRegularGradientAndPressureFromTheTimeAnglesOfTheOriginalRecedingFillings

namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix ContinuousLinearMap ClassificationInput Tod4
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel

/-- The physical end reader used to measure the cut, and the true nonlinear
metric pull of the identical signed room are the very same field. -/
theorem c30rTod6_the_true_scaled_regular_metric_read_by_the_physical_rim_is_the_actual_coordinate_pull_of_those_same_two_null_rulers
 (μ ν:ℝ)(K:Cov2):
 c30rTod6TrueScaledRegularPull μ ν K=actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) K:=by
 let C:=c30rTod6PhysicalNullRelabel μ ν
 funext z
 rw [c30rTod6_true_regular_pull_at_original_point]
 have jac:actualChartJacobian (fun x=>C x) z=c30rTod6UnequalRegularColumns μ ν:=by
   ext i j
   rw [actual_axis_jacobian (fun x=>C x) z C.differentiableAt i j,C.fderiv]
   exact c30rTod6_null_relabel_coeff μ ν i j
 change _=(actualChartJacobian (fun x=>C x) z).transpose*K (C z)*actualChartJacobian (fun x=>C x) z
 rw [jac]

/-- The physical positive wedge itself, with its actual original metric and
its actual signed continuation, supplies the full ambient C² isometry germ.
In particular the comparison limit does not need an unrelated local isometry
hypothesis when moving its maximal gauge between the two true end writers. -/
theorem c30rTod6_the_original_positive_finite_end_produces_the_whole_ambient_isometry_germ_of_its_true_Rindler_to_regular_map_in_the_same_sharp_metric
 {M:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 (X:E→M)(g:MetricField M)(K:Cov2)(μ ν κ ε:ℝ)(kp:0<κ)(ep:0<ε)
 (y:Ω)(O:Set E)(Oo:IsOpen O)(x:E):
 let F:=c30rTod5ActualRegularPositiveFiniteZoom κ ε y
 let C:=c30rTod6PhysicalNullRelabel μ ν
 let G:=c30rTod6OriginalPhysicalPositiveZoom X g μ ν κ ε y
 let B:=c30rTod6TrueScaledRegularPull μ ν K
 C (F x)∈O→EqOn K (restMassActualNativeSpacetimeTensorPull X g) O→
 WrittenIsometryAt (fun z=>ε^2 • G z) B F x:=by
 intro F C G B pO eq
 let raw:=restMassActualNativeSpacetimeTensorPull X g
 let f:=fun w:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ w
 have cc:=c30rTod5_the_true_signed_finite_zoom_reads_both_original_null_units_and_its_actual_regular_clock_on_the_whole_positive_ratio_room μ ν κ ε kp ep y
 have same:f=(fun z=>C z)∘F:=funext (fun w=>(cc.2.1 w).symm)
 have fs:ContDiff ℝ ∞ F:=cc.1
 have f₁:ContDiff ℝ ∞ f:=same ▸ (C.contDiff.comp fs)
 have room:f x∈O:=by rw [same];exact pO
 have df(z:E):fderiv ℝ f z=C.comp (fderiv ℝ F z):=by
   rw [same,fderiv_comp z C.differentiableAt (fs.differentiable (by simp) z),C.fderiv]
 have metric(z:E):ε^2 • G z=actualCoordinatePull f raw z:=by
   have jac:normalizedRindlerShapeJacobian f z=actualChartJacobian f z:=by
     ext i k
     exact (actual_axis_jacobian f z (f₁.differentiable (by simp) z) i k).symm
   have rawG:G z=ε⁻¹^2 • actualCoordinatePull f raw z:=by
     unfold G c30rTod6OriginalPhysicalPositiveZoom actualCoordinatePull
     rw [←jac]
   rw [rawG,smul_smul,←mul_pow,mul_inv_cancel₀ ep.ne',one_pow,one_smul]
 have whole:B=actualCoordinatePull C K:=
   c30rTod6_the_true_scaled_regular_metric_read_by_the_physical_rim_is_the_actual_coordinate_pull_of_those_same_two_null_rulers μ ν K
 refine ⟨fs.contDiffAt.of_le (by simp),?_⟩
 filter_upwards [f₁.continuous.continuousAt.tendsto.eventually (Oo.mem_nhds room)] with z hz
 intro a b
 unfold immersionMetric
 have one:=rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots (fun z=>C z) K (F z) C.differentiableAt (fderiv ℝ F z a) (fderiv ℝ F z b)
 rw [C.fderiv] at one
 have two:=rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots f raw z (f₁.differentiable (by simp) z) a b
 rw [df] at two
 have xy:C (F z)=f z:=cc.2.1 z
 have matchB:chartB K (C (F z)) (C (fderiv ℝ F z a)) (C (fderiv ℝ F z b))=
      chartB raw (f z) (C (fderiv ℝ F z a)) (C (fderiv ℝ F z b)):=by
   simp only [chartB_eval,xy,eq hz,raw]
 have scale:chartB (fun u=>ε^2 • G u) z a b=chartB (actualCoordinatePull f raw) z a b:=by
   simp only [chartB_eval,metric]
 rw [whole,one,matchB,scale,two]
 rfl

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_scaled_regular_metric_read_by_the_physical_rim_is_the_actual_coordinate_pull_of_those_same_two_null_rulers
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_positive_finite_end_produces_the_whole_ambient_isometry_germ_of_its_true_Rindler_to_regular_map_in_the_same_sharp_metric
