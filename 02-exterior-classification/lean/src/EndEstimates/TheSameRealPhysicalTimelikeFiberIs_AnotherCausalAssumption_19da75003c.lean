import C30RTod6OneActualTimelikeFiberCrossingSeveralOriginalUncutCompactChartsStillHasOneHeightOnTheSameStationaryMaximalSolutionByItsGlobalScalarTime
import C30RSeatHorizontalFullConormal
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S T:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [TopologicalSpace T][T2Space T][ChartedSpace V T][IsManifold CutModel ∞ T]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- In the actual canonical stationary product the native tangent read is
forced by the positive page's own registration, including when the physical
orbit moves from one angular coordinate system to the next. A single
timelike square for the original g suffices for every actual sharp parameter. -/
theorem c30rTod6_each_actual_original_timelike_fiber_of_the_retained_canonical_product_has_an_automatically_timelike_native_velocity_in_the_same_positive_chart_of_every_registered_sharp_ADM_double
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (A:ActualSpatialMetricAtlas T)(D:ActualFillingNativeADMAtlas A)(P:OpenPartialHomeomorph Q T)
 (s ν t:ℝ)(hs:s∈Icc (0:ℝ) 1)(q:ℝ→Q)(time:ℝ→ℝ):
 letI:=H.actualOrbitChartedSpace
 let Y:=fun r:ℝ=>(N.product (time r,q r)).val
 (∀p y,p∈P.source→y∈P.source→y∈(extChartAt CutModel p).source→
   let a:=extChartAt CutModel p
   P y∈(A.chart (P p)).source ∧ A.chart (P p) (P y)=a y ∧ ∀t':ℝ,
     D.metricAt ν (P p) (actualAxisRepack.symm (t',a y))=c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t',a y)))→
 q t∈P.source→MDifferentiableAt RModel CutModel q t→DifferentiableAt ℝ time t→
 c30rOriginalF H (Y t)<1→H.g (Y t) (velocity Y t) (velocity Y t)<0→
 ∃(p:T)(v:E),let e:=A.chart p
 let c:=fun r:ℝ=>actualAxisRepack.symm (time r,e (P (q r)))
 P (q t)∈e.source ∧ HasDerivAt c v t ∧ chartB (D.metricAt ν p) (c t) v v<0:=by
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro Y reg pt qd td fbelow ht
 let p:=q t
 let a:=extChartAt CutModel p
 let G:=c30rSourceRoom N p
 let c:=fun r:ℝ=>actualAxisRepack.symm (time r,a (q r))
 let cn:=fun r:ℝ=>actualAxisRepack.symm (time r,A.chart (P p) (P (q r)))
 have qs:q t∈a.source:=mem_extChartAt_source p
 have alive:c30rInsideSource H p (c t):=by
   change (actualAxisRepack (c t)).2∈a.target
   rw [show actualAxisRepack (c t)=(time t,a (q t)) from actualAxisRepack.apply_symm_apply _]
   exact a.map_source qs
 have onP:∀ᶠ r in 𝓝 t,q r∈P.source:=qd.continuousAt (P.open_source.mem_nhds pt)
 have onA:∀ᶠ r in 𝓝 t,q r∈a.source:=qd.continuousAt ((isOpen_extChartAt_source p).mem_nhds qs)
 have localR:∀ᶠ r in 𝓝 t,q r∈P.source ∧ q r∈a.source:=onP.and onA
 have cc:cn=ᶠ[𝓝 t] c:=by
   filter_upwards [localR] with r hr
   dsimp only [cn,c];rw [(reg p (q r) pt hr.1 hr.2).2.1]
 have along:(G∘c)=ᶠ[𝓝 t]Y:=by
   filter_upwards [localR] with r hr
   change (N.product ((actualAxisRepack (c r)).1,a.symm (actualAxisRepack (c r)).2)).val=(N.product (time r,q r)).val
   rw [show actualAxisRepack (c r)=(time r,a (q r)) from actualAxisRepack.apply_symm_apply _,a.left_inv hr.2]
 have cd:DifferentiableAt ℝ c t:=by
   have ac:MDifferentiableAt CutModel (𝓘(ℝ,V)) a (q t):=mdifferentiableAt_extChartAt (mem_chart_source V p)
   have v:DifferentiableAt ℝ (a∘q) t:=mdifferentiableAt_iff_differentiableAt.mp (ac.comp t qd)
   exact actualAxisRepack.symm.differentiableAt.comp t (td.prodMk v)
 let v:=deriv c t
 have dv:HasDerivAt cn v t:=cd.hasDerivAt.congr_of_eventuallyEq cc
 have old:G (c t)=Y t:=along.eq_of_nhds
 have vel:mfderiv STModel STModel G (c t) v=velocity Y t:=by
   have vs:mfderiv RModel STModel c t (1:ℝ)=v:=by rw [mfderiv_eq_fderiv];rfl
   have yg:=congrArg (fun L : ℝ →L[ℝ] E => L (1:ℝ)) (Filter.EventuallyEq.mfderiv_eq (I:=RModel) (I':=STModel) along)
   have ds:=mfderiv_comp_apply (I:=RModel) (I':=STModel) (I'':=STModel) (g:=G) (f:=c) t
     ((c30rSourceRoomSmooth N p (c t) alive).mdifferentiableAt (by simp)) cd.mdifferentiableAt (1:ℝ)
   exact (ds.trans (congrArg (fun w=>mfderiv STModel STModel G (c t) w) vs)).symm.trans yg
 have tx:c30rGlobalSharpTensor Qe s (G (c t)) (mfderiv STModel STModel G (c t) v) (mfderiv STModel STModel G (c t) v)<0:=by
   rw [vel,old];exact c30rGlobalSharpPreservesOriginalTimelike Qe s hs (Y t) fbelow _ ht
 have mx:D.metricAt ν (P p) (c t)=c30rGSharpFromOriginal N Qe p s (c t):=(reg p (q t) pt pt qs).2.2 (time t)
 have curv:chartB (D.metricAt ν (P p)) (c t) v v=chartB (c30rGSharpFromOriginal N Qe p s) (c t) v v:=by simp only [chartB_eval,mx]
 refine ⟨P p,v,(reg p (q t) pt pt qs).1,dv,?_⟩
 change chartB (D.metricAt ν (P p)) (cn t) v v<0
 rw [cc.eq_of_nhds,curv,c30rTrueSharpChartAllTangentRead N Qe p s (c t) alive]
 exact tx

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_each_actual_original_timelike_fiber_of_the_retained_canonical_product_has_an_automatically_timelike_native_velocity_in_the_same_positive_chart_of_every_registered_sharp_ADM_double
