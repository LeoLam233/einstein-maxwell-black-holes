import C30RTod6TheGeometricallyMaximalRecedingOriginalFillingsGiveAllTheirOwnPhysicalNormalsOneActualMeasuredCutAndTheSameSmallOriginalLapseWithoutAnyIndependentNormalOrJetIdentification
import C30RTod6TheActualNativePositiveEndExhaustionHasOneOpenPhysicalLorentzParameterRoomAndEventuallyContainsEveryTrueOriginalCompactAngularAndRadialWindowOfItsSameSolutions
import C30RTod6TheOriginalHyperbolicEventsOfEveryBoundedUnfilledMeridianFitActualOpenAngularAndRadialRoomsBeforeItsPositiveComparisonBookIsChosen
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "P"=>(ℝ×Ω)

private theorem trueMetricPriceInConstantUnitsOfTheSameGraph (G:Cov2)(z u:E)(t:ℝ):
 chartB (fun x=>t • G x) z u u=t*chartB G z u u:=by
 simp only [chartB_eval,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 ring

private theorem theActualZoomOfTheUnscaledPhysicalMeridianAtTheSameAngle
 (h:V→ℝ)(κ ε:ℝ)(ep:0<ε)(y:Ω)(p:P):
 let L:=c30rTod6TrueNormalizedPositiveMeridianLinear ε
 let q:=L (p-(0,y))
 c30rTod5ActualRegularPositiveFiniteZoom κ ε y (actualGraphTiltedRepackImmersion h q)=
   c30rTod6ActualBoostedMeridianRead (κ*h q) p:=by
 intro L q
 have h₀ : ε * q 0 = p.1 := by
   simp [q,L,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,ep.ne',mul_assoc,mul_comm,mul_left_comm] <;> field_simp <;> ring
 have h₁ : ε * q 1 = p.2.1-y.1 := by
   simp [q,L,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,ep.ne',mul_assoc,mul_comm,mul_left_comm] <;> field_simp <;> ring
 have h₂ : ε * q 2 = p.2.2-y.2 := by
   simp [q,L,c30rTod6TrueNormalizedPositiveMeridianLinear,ContinuousLinearMap.smulRight_apply,endUnitAxis,ep.ne',mul_assoc,mul_comm,mul_left_comm] <;> field_simp <;> ring
 change c30rTod5CanonicalTravelSlots.symm ((ε*q 0)*Real.sinh (κ*h q),(ε*q 0)*Real.cosh (κ*h q),y.1+ε*q 1,y.2+ε*q 2)=c30rTod5CanonicalTravelSlots.symm (p.1*Real.sinh (κ*h q),p.1*Real.cosh (κ*h q),p.2)
 rw [h₀,h₁,h₂]
 have a₁:y.1+(p.2.1-y.1)=p.2.1:=by ring
 have a₂:y.2+(p.2.2-y.2)=p.2.2:=by ring
 rw [a₁,a₂]


/-- The physical zero's true timelike unit and its three actual tangent columns give
the unscaled radial test used to produce the signed limit. The tested vector is
the derivative of its *own* boosted meridian at fixed original receiving angle. -/
theorem c30rTod6_the_actual_original_positive_compact_filling_pays_the_spacelike_radial_test_of_its_own_regular_meridian_at_each_physically_uncut_point
 {M:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 (X:E→M)(g:ℝ→MetricField M)(K:ℝ→Cov2)(μ ν κ ε:ℝ)(kp:0<κ)(ep:0<ε)
 (y:Ω)(s:ℕ→ℝ)(h:ℕ→V→ℝ)
 (S:C30RTod6OriginalUncutPhysicalFillingGeometry (fun w=>c30rTod6OriginalPhysicalPositiveZoom X (g w) μ ν κ ε y) s h)
 (i:ℕ)(p:P)(O:Opens E):
 let L:=c30rTod6TrueNormalizedPositiveMeridianLinear ε
 let C:=fun a:P=>L (a-(0,y))
 let q:=C p
 let j:=actualGraphTiltedRepackImmersion (h i)
 let F:=c30rTod5ActualRegularPositiveFiniteZoom κ ε y
 let C₄:=c30rTod6PhysicalNullRelabel μ ν
 let t:=fun b:ℝ=>κ*h i (C (b,p.2))
 let b:=t p.1
 let b':=deriv t p.1
 let v:=c30rTod5CanonicalTravelSlots.symm (Real.sinh b+p.1*Real.cosh b*b',Real.cosh b+p.1*Real.sinh b*b',(0:Ω))
 q∈S.uncut i→C₄ (F (j q))∈O→EqOn (K (s i)) (restMassActualNativeSpacetimeTensorPull X (g (s i))) O→
 0≤chartB (c30rTod6TrueScaledRegularPull μ ν (K (s i))) (c30rTod6ActualBoostedMeridianRead b p) v v:=by
 intro L C q j F C₄ t b b' v inside inO matchG
 let G:=c30rTod6OriginalPhysicalPositiveZoom X (g (s i)) μ ν κ ε y
 let B:=c30rTod6TrueScaledRegularPull μ ν (K (s i))
 let c:=fun a:ℝ=>C (a,p.2)
 let l:=L (1,0)
 have pair:HasDerivAt (fun a:ℝ=>((a,p.2):P)) (1,0) p.1:=(hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
 have dc:HasDerivAt c l p.1:=L.hasFDerivAt.comp_hasDerivAt p.1 (pair.sub_const ((0,y):P))
 have hs:DifferentiableAt ℝ (h i) q:=((S.graphS i).contDiffAt ((S.openUncut i).mem_nhds inside)).differentiableAt (by simp)
 have tj:DifferentiableAt ℝ j q:=actualAxisRepack.symm.differentiableAt.comp q (hs.prodMk differentiableAt_id)
 have td:DifferentiableAt ℝ t p.1:=(hs.comp p.1 dc.differentiableAt).const_mul κ
 have dt:HasDerivAt t b' p.1:=td.hasDerivAt
 have d₀:=((hasDerivAt_id p.1).mul ((Real.hasDerivAt_sinh b).comp p.1 dt))
 have d₁:=((hasDerivAt_id p.1).mul ((Real.hasDerivAt_cosh b).comp p.1 dt))
 have dlegs:HasDerivAt (fun a:ℝ=>c30rTod6ActualBoostedMeridianRead (t a) (a,p.2)) v p.1:=by
   have both:=d₀.prodMk (d₁.prodMk (hasDerivAt_const p.1 p.2))
   have dz:=c30rTod5CanonicalTravelSlots.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p.1 both
   simpa only [v,b,c30rTod6ActualBoostedMeridianRead,Function.comp_def,Pi.mul_apply,_root_.id_eq,one_mul,mul_assoc,
      ContinuousLinearEquiv.coe_coe] using dz
 have ident: (fun a:ℝ=>F (j (c a)))=(fun a:ℝ=>c30rTod6ActualBoostedMeridianRead (t a) (a,p.2)):=
   funext (fun a=>theActualZoomOfTheUnscaledPhysicalMeridianAtTheSameAngle (h i) κ ε ep y (a,p.2))
 have isom:=c30rTod6_the_original_positive_finite_end_produces_the_whole_ambient_isometry_germ_of_its_true_Rindler_to_regular_map_in_the_same_sharp_metric X (g (s i)) (K (s i)) μ ν κ ε kp ep y O O.isOpen (j q) inO matchG
 let w:=fderiv ℝ j q l
 have djc : HasDerivAt (j ∘ c) w p.1 := tj.hasFDerivAt.comp_hasDerivAt p.1 dc
 have dF : HasFDerivAt F (fderiv ℝ F (j q)) ((j ∘ c) p.1) := (isom.smooth.differentiableAt (by norm_num)).hasFDerivAt
 have chain : HasDerivAt (fun a:ℝ=>F (j (c a))) (fderiv ℝ F (j q) w) p.1 := dF.comp_hasDerivAt p.1 djc
 rw [ident] at chain
 have col:fderiv ℝ F (j q) w=v:=chain.unique dlegs
 have atPoint:F (j q)=c30rTod6ActualBoostedMeridianRead b p:=theActualZoomOfTheUnscaledPhysicalMeridianAtTheSameAngle (h i) κ ε ep y p
 have trueForm:chartB B (F (j q)) (fderiv ℝ F (j q) w) (fderiv ℝ F (j q) w)=ε^2*chartB G (j q) w w:=
   (isom.germ.self_of_nhds w w).trans (trueMetricPriceInConstantUnitsOfTheSameGraph G (j q) w (ε^2))
 have nn:=S.intrinsic i q inside
 obtain ⟨I,ip⟩:=S.lor _ (S.event i inside)
 let N:=S.observer i q
 have un:graphMinkowskiPair (I N) (I N)= -1:=(ip N N).symm.trans nn.2.1
 have orth:graphMinkowskiPair (I N) (I w)=0:=(ip N w).symm.trans (nn.2.2.1 l)
 have wp:0≤chartB G (j q) w w:=by
   rw [ip]
   by_cases z:I w=0
   · simp [z,graphMinkowskiPair]
   · exact (actualGraph_minkowski_orthogonal_to_unit_timelike_positive (I N) (I w) un orth z).le
 rw [←atPoint,←col,trueForm]
 exact mul_nonneg (sq_nonneg _) wp

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_original_positive_compact_filling_pays_the_spacelike_radial_test_of_its_own_regular_meridian_at_each_physically_uncut_point
