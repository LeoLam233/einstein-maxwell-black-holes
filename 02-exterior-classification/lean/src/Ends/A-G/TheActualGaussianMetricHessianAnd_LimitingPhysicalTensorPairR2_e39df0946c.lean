import C30RSeatEndsTheUniformScaledWordsOfTheTrueDegenerateMaterialFieldGiveItsActualMetricHessianAndMaxwellGradientForPassingTheNativeEinsteinMaxwellSystemToTheLimitR2
import TOD4_DEGENERATE_END_ACTUAL_NH_SAME_NATIVE_PHYSICAL_LIMIT
import TOD4_DEGENERATE_END_ACTUAL_NH_SMOOTH_STATIONARY_FIELDS
open Set Filter Function Topology
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.ChartCovariance ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]





/-- Multiplication by the two actual radial legs restores the charged
Gaussian metric from the six normalized readings and their Hessians. -/
theorem the_six_own_charged_gaussian_normalized_Hessians_give_the_genuine_native_Hessian_of_every_component_of_the_same_dilated_metric
 (g:Cov2)(W:Set SpaceTimeModel)(wo:IsOpen W)(x:SpaceTimeModel)
 (ε:ℕ→ℝ)(pos:∀n,0<ε n)(inside:∀n,actualNHDilation (ε n) x∈W)
 (a b c d e h:SpaceTimeModel→ℝ)(repr:EqOn (actualNHTailMetric a b c d e h) g W)
 (jet:∀f:SpaceTimeModel→ℝ,f=a ∨ f=b ∨ f=c ∨ f=d ∨ f=e ∨ f=h→
  ActualNHScalarSecondJetConvergence x (fun n=>f∘actualNHDilation (ε n)) (f∘actualNHReferenceRadialScaleCL 0)):
 let L:=actualNHReferenceRadialScaleCL 0
 let G:=actualNHTailMetric (a∘ L) (b∘ L) (c∘ L) (d∘ L) (e∘ L) (h∘ L)
 ∀i j:Ix4,ActualNHScalarSecondJetConvergence x
  (fun n y=>actualCoordinatePull (actualNHDilation (ε n)) g y i j) (fun y=>G y i j):=by
 intro L G i j
 let D:=fun n=>actualNHDilation (ε n)
 let V:=fun n=>actualNHTailMetric (a∘(D n)) (b∘(D n)) (c∘(D n)) (d∘(D n)) (e∘(D n)) (h∘(D n))
 have cont(n:ℕ):Continuous (D n):=by
   have id:(fun y=>gncActualFourQuadrantBoostCL (ε n)⁻¹ y)=D n:=
     funext (gnc_actual_four_quadrant_boost_is_same_linear_map _)
   rw [←id];exact (gncActualFourQuadrantBoostCL _).continuous
 have same(n:ℕ):(fun y=>V n y i j)=ᶠ[𝓝 x](fun y=>actualCoordinatePull (D n) g y i j):=by
   filter_upwards [((cont n).tendsto x).eventually (wo.mem_nhds (inside n))] with y yh
   have E:=actualNH_same_native_dilation_keeps_all_gaussian_metric_coefficients (ε n) (pos n).ne' a b c d e h
   change actualNHTailMetric (a∘(D n)) (b∘(D n)) (c∘(D n)) (d∘(D n)) (e∘(D n)) (h∘(D n)) y i j=_
   rw [←E]
   rw [actualNH_same_native_dilation_covariant_two_slots,actualNH_same_native_dilation_covariant_two_slots,repr yh]
 have r:=a_time_independent_native_radial_polynomial_or_constant_has_its_literal_second_jet_limit x (axisRead 1) (axisRead 1).contDiff
 have a':=r.mul (r.mul (jet a (by tauto)))
 have b':=r.mul (jet b (by tauto))
 have c':=r.mul (jet c (by tauto))
 have d':=jet d (by tauto);have e':=jet e (by tauto);have h':=jet h (by tauto)
 have cn(v:ℝ) := a_time_independent_native_radial_polynomial_or_constant_has_its_literal_second_jet_limit x (fun _=>v) contDiff_const
 apply a_true_second_jet_is_unchanged_by_actual_germ_identities_for_the_same_metric_components x _ _ _ _ _ same EventuallyEq.rfl
 fin_cases i <;> fin_cases j <;>
   first | exact a' | exact b' | exact c' | exact d' | exact e' | exact h' | exact cn 0 | exact cn 1

/-- The six antisymmetric components are the old electric density,
the two true normalized mixed electric readings, the two radial magnetic
readings and the old screen flux. -/
def actualDegenerateOriginalWrittenFaraday (f x y i j b:SpaceTimeModel→ℝ):Cov2:=fun z=>
  let r:=axisRead 1 z
  !![0,f z,r*x z,r*y z; -f z,0,i z,j z; -(r*x z),-i z,0,b z; -(r*y z),-j z,-b z,0]

theorem the_same_six_original_charged_scalars_pay_all_first_jets_of_the_actual_dilation_of_the_Faraday_form
 (F:Cov2)(W:Set SpaceTimeModel)(wo:IsOpen W)(x:SpaceTimeModel)
 (ε:ℕ→ℝ)(pos:∀n,0<ε n)(lim:Tendsto ε atTop (𝓝 0))(inside:∀n,actualNHDilation (ε n) x∈W)
 (a b c d e h:SpaceTimeModel→ℝ)(repr:EqOn (actualDegenerateOriginalWrittenFaraday a b c d e h) F W)
 (jet:∀f:SpaceTimeModel→ℝ,f=a ∨ f=b ∨ f=c ∨ f=d ∨ f=e ∨ f=h→
   ActualNHScalarFirstJetConvergence x (fun n=>f∘actualNHDilation (ε n)) (f∘actualNHReferenceRadialScaleCL 0)):
 let L:=actualNHReferenceRadialScaleCL 0
 let F₀:=actualDegenerateOriginalWrittenFaraday (a∘ L) (b∘ L) (c∘ L) (fun _=>0) (fun _=>0) (h∘ L)
 ∀i j:Ix4,ActualNHScalarFirstJetConvergence x
  (fun n y=>actualCoordinatePull (actualNHDilation (ε n)) F y i j) (fun y=>F₀ y i j):=by
 intro L F₀ i j
 let D:=fun n=>actualNHDilation (ε n)
 let V:=fun n=>actualDegenerateOriginalWrittenFaraday (a∘(D n)) (b∘(D n)) (c∘(D n))
     (fun z=>ε n*d (D n z)) (fun z=>ε n*e (D n z)) (h∘(D n))
 have cont(n:ℕ):Continuous (D n):=by
   have id:(fun y=>gncActualFourQuadrantBoostCL (ε n)⁻¹ y)=D n:=funext (gnc_actual_four_quadrant_boost_is_same_linear_map _)
   rw [←id];exact (gncActualFourQuadrantBoostCL _).continuous
 have same(n:ℕ):(fun y=>V n y i j)=ᶠ[𝓝 x](fun y=>actualCoordinatePull (D n) F y i j):=by
   filter_upwards [((cont n).tendsto x).eventually (wo.mem_nhds (inside n))] with y yh
   have rr:axisRead 1 (D n y)=ε n*axisRead 1 y:=(actualNH_same_native_dilation_axis_reads _ _).2.1
   rw [actualNH_same_native_dilation_covariant_two_slots,←repr yh]
   fin_cases i <;> fin_cases j <;>
     simp [V,actualDegenerateOriginalWrittenFaraday,actualNHDilationWeights,Function.comp_apply,rr,D] <;>
     field_simp [(pos n).ne'] <;> ring
 have r:=(a_time_independent_native_radial_polynomial_or_constant_has_its_literal_second_jet_limit x (axisRead 1) (axisRead 1).contDiff).first
 have small:ActualNHScalarFirstJetConvergence x (fun n _=>ε n) (fun _=>0):=by
   refine ⟨fun n=>differentiableAt_const _,differentiableAt_const _,lim,?_⟩
   intro i
   have cz(v:ℝ):chartPartial (fun _:SpaceTimeModel=>v) x i=0:=by
     change fderiv ℝ (fun _:SpaceTimeModel=>v) x (eAxis i)=0
     simp
   simpa only [cz] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
 have a':=jet a (by tauto)
 have b':=r.mul (jet b (by tauto))
 have c':=r.mul (jet c (by tauto))
 have dd:=small.mul (jet d (by tauto))
 have ee:=small.mul (jet e (by tauto))
 have d':ActualNHScalarFirstJetConvergence x (fun n z=>ε n*d (D n z)) (fun _=>0):=by
   refine dd.congrNativeGerm (fun n=>EventuallyEq.rfl) (Eventually.of_forall fun _=>zero_mul _)
 have e':ActualNHScalarFirstJetConvergence x (fun n z=>ε n*e (D n z)) (fun _=>0):=by
   refine ee.congrNativeGerm (fun n=>EventuallyEq.rfl) (Eventually.of_forall fun _=>zero_mul _)
 have h':=jet h (by tauto)
 have zero:=ActualNHScalarFirstJetConvergence.constant (x:=x) 0
 apply ActualNHScalarFirstJetConvergence.congrNativeGerm (f:=fun n y=>V n y i j) (F:=fun y=>F₀ y i j) _ same EventuallyEq.rfl
 fin_cases i <;> fin_cases j <;> first
   | exact zero | exact a' | exact a'.neg | exact b' | exact b'.neg | exact c' | exact c'.neg
   | exact d' | exact e' | exact h' | exact h'.neg | exact d'.neg | exact e'.neg
   | exact d'.neg.congrNativeGerm (fun _=>EventuallyEq.rfl) (Eventually.of_forall fun _=>neg_zero)
   | exact e'.neg.congrNativeGerm (fun _=>EventuallyEq.rfl) (Eventually.of_forall fun _=>neg_zero)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_six_own_charged_gaussian_normalized_Hessians_give_the_genuine_native_Hessian_of_every_component_of_the_same_dilated_metric
#print axioms EMClassification.C30RSeatEnds.the_same_six_original_charged_scalars_pay_all_first_jets_of_the_actual_dilation_of_the_Faraday_form
