import C30RTod6TheGenuineInverseMeridianOfOnePuncturedComparisonLimitProducesItsSmoothSpatialRegraphAndExactTimeMixingImmersionOnEveryTruePositiveRadius
import C30RTod6TheSameTrueSmoothPuncturedFiniteLimitRecoversItsGeometricZeroTraceInItsOwnActualFutureNormalFromItsFullNonstationaryEquation
import C30RTod6BothTrueNullRulersOfThePuncturedSharpMetricGiveTheActualNonlinearRindlerToRegularWriterAnAmbientIsometryOnItsEntirePhysicalPositiveGerm
import C30RTod6TheNonlinearRegularRegraphOfTheOneTruePuncturedMaximalSectionInheritsItsOwnFutureZeroTraceWithoutAssumingAnInverseRulerOrTheSignOfItsNormal

namespace EMClassification.C30RSeatEnds
open Set Filter Function TopologicalSpace Matrix ContinuousLinearMap ClassificationInput Tod4
open Tod3.Recovery Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "P" => (ℝ×Ω)
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}

private theorem tod6_constant_units_of_actual_immersion_Gram (G:Cov2)(j:V→E)(r:ℝ)(a:V):
 actualGraphImmersionNativeH (fun w=>r • G w) j a=r • actualGraphImmersionNativeH G j a:=by
 ext i k
 let vi:=fderiv ℝ j a (endUnitAxis i)
 let vk:=fderiv ℝ j a (endUnitAxis k)
 change chartB (fun z=>r • G z) (j a) vi vk=r * chartB G (j a) vi vk
 simp only [chartB_eval,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 ring

/-- The punctured limit obtained in the *actual sharp metric at s* has
the true geometric maximal gauge in its regular half-room. The only
equation input is the original normalized Rindler limit equation with
its nonstationary lower source. The radial inverse, both ambient norms,
the spatial and time changes, and the sign of the regular normal are
handled on the same physical germ; no regular maximality is supplied. -/
theorem c30rTod6_the_regular_positive_half_of_the_punctured_actual_sharp_comparison_limit_solves_its_own_maximal_gauge_from_the_original_scaled_equation
 (Qe:ActualNormalizedErnstPotentials H)(s:ℝ)(X:E→M)(K:Cov2)(μ ν κ ε:ℝ)(kp:0<κ)(ep:0<ε)
 (y:Ω)(t ρ w:P→ℝ)(O:Set Ω)(Oo:IsOpen O)(δ:ℝ)(Uold:Opens V)(Wold Wreg Wsigned:Opens E)(x:V):
 let U:Set P:=Ioo (0:ℝ) δ×ˢO
 let Up:Set P:=Ioo (0:ℝ) (δ/2)×ˢO
 let Q:=c30rTod6TrueRegularSpatialFoot
 let J:=fun a:V=>(ε*a 0,(y.1+ε*a 1,y.2+ε*a 2))
 let R:=fun a:V=>(ρ (Q a)/ε) • endUnitAxis 0 + ((a 1-y.1)/ε) • endUnitAxis 1 + ((a 2-y.2)/ε) • endUnitAxis 2
 let h:=fun a:V=>t (J a)/κ
 let v:=w∘Q
 let j:=actualGraphTiltedRepackImmersion h
 let jr:=actualGraphTiltedRepackImmersion v
 let F:=c30rTod5ActualRegularPositiveFiniteZoom κ ε y
 let C:=c30rTod6PhysicalNullRelabel μ ν
 let g:=c30rGlobalSharpTensor Qe s
 let G:=c30rTod6OriginalPhysicalPositiveZoom X g μ ν κ ε y
 let B:=c30rTod6TrueScaledRegularPull μ ν K
 let p:=actualGraphVerticalPhysicalSlope h
 let q:=actualGraphVerticalPhysicalSlope v
 let N:=fun a=>stationaryGraphNormalCoord B q (jr a)
 ContDiffOn ℝ ∞ t U→ContDiffOn ℝ ∞ ρ Up→ContDiffOn ℝ ∞ w Up→
 (∀u∈Up,(ρ u,u.2)∈U ∧ ρ u*Real.cosh (t (ρ u,u.2))=u.1 ∧ w u=ρ u*Real.sinh (t (ρ u,u.2)))→
 Q x∈Up→R x∈Uold→MapsTo J Uold U→MapsTo j Uold Wold→jr x∈Wreg→
 C (F (j (R x)))∈Wsigned→EqOn K (restMassActualNativeSpacetimeTensorPull X g) Wsigned→
 (∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) Wold)→(∀z∈Wold,(G z).det<0)→(∀z∈Wold,(G z).transpose=G z)→
 (∀z∈Wold,∃L:E≃L[ℝ]E,∀a b,chartB G z a b=graphMinkowskiPair (L a) (L b))→
 (∀i k,ContDiffOn ℝ ∞ (fun z=>B z i k) Wreg)→(∀z∈Wreg,(B z).det<0)→(∀z∈Wreg,(B z).transpose=B z)→
 (∃L:E≃L[ℝ]E,∀a b,chartB B (jr x) a b=graphMinkowskiPair (L a) (L b))→chartB B (jr x) (eAxis 0) (eAxis 0)<0→
 (∀a∈Uold,0<stationaryGraphPressure G p (j a))→
 (∀a∈Uold,actualGraphTiltedWrittenJetResidual (fun i=>actualGraphVerticalFrozenJetFlux G i.succ)
 (actualGraphVerticalOriginalLowerSource G) (actualGraphFullJetDisplay h a) (graphCoreHessian h a)=0)→
 0<stationaryGraphPressure B q (jr x) ∧ chartB B (jr x) (N x) (N x)= -1 ∧
 (∀d,chartB B (jr x) (N x) (fderiv ℝ jr x d)=0) ∧ actualGraphImmersionMaximalGauge B jr N x=0:=by
 intro U Up Q J R h v j jr F C g G B p q N ts rs ws inv xp ax jU jw xW yes field gs gd gy gl bs bd bSym bl btime pressure law
 let a:=R x
 let z:=j a
 let A:Cov2:=fun w=>ε^2 • G w
 let n:=fun a=>stationaryGraphNormalCoord G p (j a)
 let nA:=fun a=>ε⁻¹ • n a
 have foot:ContDiff ℝ ∞ Q:=c30rTod6_the_three_true_regular_spatial_slots_form_one_smooth_reader
 have cs0:ContDiff ℝ ∞ (fun a:V=>a 0):=contDiff_fst.comp foot
 have cs1:ContDiff ℝ ∞ (fun a:V=>a 1):=contDiff_fst.comp (contDiff_snd.comp foot)
 have cs2:ContDiff ℝ ∞ (fun a:V=>a 2):=contDiff_snd.comp (contDiff_snd.comp foot)
 have ev:ContDiff ℝ ∞ J:=(contDiff_const.mul cs0).prodMk
   ((contDiff_const.add (contDiff_const.mul cs1)).prodMk (contDiff_const.add (contDiff_const.mul cs2)))
 have hs:ContDiffOn ℝ 2 h Uold:=((ts.comp ev.contDiffOn jU).div_const κ).of_le (by simp)
 have vs:DifferentiableAt ℝ v x:=((ws.contDiffAt ((isOpen_Ioo.prod Oo).mem_nhds xp)).comp x foot.contDiffAt).differentiableAt (by simp)
 obtain ⟨_,rS,jS,same⟩:=c30rTod6_the_actual_original_positive_inverse_meridian_writes_the_regular_graph_as_the_true_nonlinear_Rindler_immersion_on_each_open_germ_of_the_same_limit
   t ρ w O Oo δ κ ε kp ep y ts rs inv x xp
 have isom:=c30rTod6_the_original_positive_finite_end_produces_the_whole_ambient_isometry_germ_of_its_true_Rindler_to_regular_map_in_the_same_sharp_metric X g K μ ν κ ε kp ep y Wsigned Wsigned.isOpen z yes field
 obtain ⟨gram,un,_,orth,mean⟩:=c30rTod6_the_true_smooth_punctured_limit_solves_the_actual_geometric_maximal_equation_with_its_own_nonstationary_future_normal_and_induced_gram
   G h Uold Wold gs gd gy gl hs jw pressure law a ax
 have zW:z∈Wold:=jw ax
 have gj:MetricJetAt G z:=fun i k=>((gs i k).contDiffAt (Wold.isOpen.mem_nhds zW)).differentiableAt (by simp)
 have scale:=c30rTod5_the_actual_annular_metric_normalization_preserves_its_original_maximal_gauge_and_unit_normal G j n a ε ep
   (isUnit_iff_ne_zero.mpr (gd z zW).ne) gj gram
 have us:chartB A z (nA a) (nA a)= -1:=scale.1.trans un
 have os(d:V):chartB A z (nA a) (fderiv ℝ j a d)=0:=(scale.2.1 d).trans (by have od:chartB G (j a) (n a) (fderiv ℝ j a d)=0:=orth d;rw [od,mul_zero])
 have ma:actualGraphImmersionMaximalGauge A j nA a=0:=by
   have z0:actualGraphImmersionMaximalGauge G j n a=0:=mean
   simpa only [A,nA,z0,mul_zero] using scale.2.2
 have ag:IsUnit (actualGraphImmersionNativeH A j a).det:=by
   rw [show actualGraphImmersionNativeH A j a=ε^2 • actualGraphImmersionNativeH G j a from tod6_constant_units_of_actual_immersion_Gram G j _ a,Matrix.det_smul]
   exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ep.ne')) gram.ne_zero)
 have ac(i k:Ix4):ContDiffOn ℝ ∞ (fun z=>A z i k) Wold:=contDiffOn_const.mul (gs i k)
 have ad(v:E)(hv:v∈Wold):(A v).det≠0:=by
   change (ε^2 • G v).det≠0;rw [Matrix.det_smul]
   exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ep.ne')) (gd v hv).ne
 have asy(v:E)(hv:v∈Wold):(A v).transpose=A v:=by
   change (ε^2 • G v).transpose=ε^2 • G v;rw [Matrix.transpose_smul,gy v hv]
 exact c30rTod6_a_genuine_time_mixing_regraph_of_the_true_punctured_maximal_immersion_has_its_own_regular_future_normal_and_zero_trace_without_a_separate_normal_or_inverse_Jacobian
   A B F R j nA v x Wold Wreg Wold.isOpen Wreg.isOpen
   (c30rTod5_the_true_signed_finite_zoom_reads_both_original_null_units_and_its_actual_regular_clock_on_the_whole_positive_ratio_room μ ν κ ε kp ep y).1
   (rS.of_le (by simp)) (jS.of_le (by simp)) vs ac bs ad (fun z hz=>(bd z hz).ne) asy bSym zW xW isom same ag us os ma bl btime
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_regular_positive_half_of_the_punctured_actual_sharp_comparison_limit_solves_its_own_maximal_gauge_from_the_original_scaled_equation
