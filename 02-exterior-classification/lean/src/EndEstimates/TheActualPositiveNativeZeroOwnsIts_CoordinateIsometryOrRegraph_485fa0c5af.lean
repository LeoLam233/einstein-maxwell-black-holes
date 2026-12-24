import C30RTod6TheActualFiniteMaterialEventAndTheSameRetainedNativeTensorProduceOneTwoWaySpacetimeIsometryWithTheirOwnClockAndIdenticalPositiveGraph
import C30RTod6AnActualRecedingCompactResidualSuppliesItsEntireGeometricMaximalEquationAndCanonicalFutureNormalDirectlyAfterTheGenuineLocalTimeMixingAndUnitChange
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology Metric Matrix ContinuousLinearMap TopologicalSpace ClassificationInput WedgeEdge Tod3.SpinClifford Tod4 Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.Recovery Tod3.SpinClifford
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
variable {M S T:Type*}[TopologicalSpace M][ChartedSpace E M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [TopologicalSpace T][T2Space T][ChartedSpace V T][IsManifold CutModel ∞ T]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- Every native compact zero, at its own positively retained physical
graph, satisfies the full tilted maximal equation in the real material
window. A scalar equality of its original time and native height on this
very graph suffices. The spacetime inverse isometry, all second-order
spatial reread information, native chart choice and graph immersion germ
are conclusions of the physical identification, not solver hypotheses. -/
theorem c30rTod6_every_original_solved_compact_positive_sharp_double_supplies_the_entire_geometric_maximal_law_of_its_actual_regular_graph_from_its_own_material_clock_and_its_literal_retained_four_tensor
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (A:ActualSpatialMetricAtlas T)(D:ActualFillingNativeADMAtlas A)(P:OpenPartialHomeomorph Q T)(s ν β:ℝ)(bp:0<β)
 (u:T→ᵇℝ)(C:∀p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)
 (adm:D.pressureAdmissible ν u)(zero:actualFillingCompactADMPhysicalResidual A D ν u=0)
 (Lor:∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v w,chartB (D.metricAt ν p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w))
 (W:Opens E)(time:E→ℝ)(q:E→Q)(w:V→ℝ)(x:V)(ws:ContDiffAt ℝ ∞ w x):
 letI:=H.actualOrbitChartedSpace
 let Y:=fun z:E=>(N.product (time z,q z)).val
 let B:=fun z:E=>β^2 • restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s) z
 let k:=actualGraphTiltedRepackImmersion w
 let Qw:=actualGraphVerticalPhysicalSlope w
 let n:=stationaryGraphNormalCoord B Qw∘k
 (∀p y,p∈P.source→y∈P.source→y∈(extChartAt CutModel p).source→
   let a:=extChartAt CutModel p
   P y∈(A.chart (P p)).source ∧ A.chart (P p) (P y)=a y ∧ ∀t:ℝ,
   D.metricAt ν (P p) (actualAxisRepack.symm (t,a y))=c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,a y)))→
 (∀z∈W,q z∈P.source ∧ ContDiffAt ℝ ∞ time z ∧ ContMDiffAt STModel CutModel ∞ q z ∧ IsUnit (B z).det)→
 (∀i j,ContDiffOn ℝ ∞ (fun z=>B z i j) W)→(∀z∈W,(B z).transpose=B z)→k x∈W→
 (∀ᶠ y in 𝓝 x,time (k y)=u (P (q (k y))))→
 (∃L:E≃L[ℝ]E,∀v v',chartB B (k x) v v'=graphMinkowskiPair (L v) (L v'))→
 chartB B (k x) (eAxis 0) (eAxis 0)<0→
 0<stationaryGraphPressure B Qw (k x) ∧ chartB B (k x) (n x) (n x)= -1 ∧
 chartB B (k x) (n x) (eAxis 0)<0 ∧ (∀v,chartB B (k x) (n x) (fderiv ℝ k x v)=0) ∧
 actualGraphImmersionMaximalGauge B k n x=0:=by
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro Y B k Qw n reg data bc byr wo root lor tim
 let z:=k x
 let p:=q z
 let a:=extChartAt CutModel p
 let χ:=fun z:E=>actualAxisRepack.symm (time z,a (q z))
 let G:=D.metricAt ν (P p)
 obtain ⟨e,center,small,ee,forward,inv⟩:=c30rTod6_the_retained_original_product_supplies_both_true_spacetime_isometries_from_its_actual_material_event_and_the_original_native_compact_double_tensor_without_a_second_chosen_end_chart N Qe A D P s ν β W time q z wo reg data
 let chart:=A.chart (P p)
 let R:V→V:=fun y=>a (q (k y))
 let h:V→ℝ:=u∘chart.symm
 let j:=actualGraphTiltedRepackImmersion h
 have ks:ContDiffAt ℝ ∞ k x:=actualAxisRepack.symm.contDiff.contDiffAt.comp x (ws.prodMk contDiffAt_id)
 have χs:ContDiffAt ℝ ∞ χ z:=(forward z center).2.2.2.2.1
 let π:E→V:=fun v=>(actualAxisRepack v).2
 have ps:ContDiff ℝ ∞ π:=contDiff_snd.comp actualAxisRepack.contDiff
 have Rwa:R=π∘(χ∘k):=by funext y;change a (q (k y))=(actualAxisRepack (actualAxisRepack.symm (time (k y),a (q (k y))))).2;rw [actualAxisRepack.apply_symm_apply]
 have rs:ContDiffAt ℝ 2 R x:=by
   rw [Rwa];exact (ps.contDiffAt.comp x (χs.comp x ks)).of_le (by simp)
 have near:∀ᶠ y in 𝓝 x,k y∈e.source:=ks.continuousAt (e.open_source.mem_nhds center)
 have reread:∀ᶠ y in 𝓝 x,e (k y)=j (R y):=by
   filter_upwards [near,root] with y ky zy
   have hq:=forward (k y) ky
   have equal:chart (P (q (k y)))=R y:=hq.2.2.1
   have case_:time (k y)=h (R y):=by
     change time (k y)=u (chart.symm (R y))
     rw [←equal,chart.left_inv hq.2.1];exact zy
   rw [ee]
   change actualAxisRepack.symm (time (k y),R y)=actualAxisRepack.symm (h (R y),R y)
   rw [case_]
 have germ:k=ᶠ[𝓝 x]e.symm∘(j∘R):=by
   filter_upwards [near,reread] with y ky py
   exact (e.left_inv ky).symm.trans (congrArg e.symm py)
 have jx:e (k x)=j (R x):=reread.self_of_nhds
 have it:j (R x)∈e.target:=jx ▸ e.map_source center
 have iso:WrittenIsometryAt (fun a=>β^2 • G a) B e.symm (j (R x)):=(inv _ it).2
 let O:Opens V:=⟨chart.target,chart.open_target⟩
 have aligned:=forward z center
 have ix:R x∈O:=by
   change a (q z)∈chart.target
   rw [←aligned.2.2.1];exact chart.map_source aligned.2.1
 exact c30rTod6_the_genuine_compact_ADM_residual_supplies_its_regular_future_normal_and_zero_geometric_trace_after_its_actual_local_time_mixing_reread_in_any_positive_metric_units A D ν (P p) u C adm zero O (fun _ v=>v) (Lor (P p))
   B W bc (fun z hz=>(data z hz).2.2.2.ne_zero) byr e.symm R w β bp x rs (ws.differentiableAt (by simp)) ix wo iso germ lor tim

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_original_solved_compact_positive_sharp_double_supplies_the_entire_geometric_maximal_law_of_its_actual_regular_graph_from_its_own_material_clock_and_its_literal_retained_four_tensor
