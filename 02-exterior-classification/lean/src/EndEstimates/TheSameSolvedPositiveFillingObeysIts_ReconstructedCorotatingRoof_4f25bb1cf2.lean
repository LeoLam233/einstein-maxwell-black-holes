import C30RTod6TheActualPositiveNativeZeroOwnsItsEntireGeometricMaximalEquationInTheMovingFinitePhysicalRoomWithoutAPostulatedLocalCoordinateIsometryOrRegraph
import C30RTod6TheInstalledSharpBandItselfAndItsFixedRimBoundGiveEveryMaterialPointOfARealRetainedDepthAnnulusItsUniqueSmoothCorotatingMaximalGraph
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology Metric Matrix ContinuousLinearMap TopologicalSpace ClassificationInput WedgeEdge Tod3.SpinClifford Tod4 Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.Recovery
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
variable {M S T:Type*}[TopologicalSpace M][ChartedSpace E M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [TopologicalSpace T][T2Space T][ChartedSpace V T][IsManifold CutModel ∞ T]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

/-- The physical material-event equality in the open positive room identifies every actual sharp pullback slot, at every real parameter, in the very same normalization. -/
theorem c30rTod6_the_literal_material_event_identifies_the_entire_normalized_rindler_metric_with_its_own_stationary_product_pull_on_the_same_open_room
 (Qe:ActualNormalizedErnstPotentials H)(X Y:E→M)(μ ν κ ε:ℝ)(a:Ω)(W:Opens E):
 let f:=fun z:E=>c30rTod5LiftArmScreen a+ε • actualTwoRatioRindlerShape μ ν κ z
 (∀z∈W,MDifferentiableAt STModel STModel X (f z))→
 (∀z∈W,Y z=X (f z))→∀s:ℝ,EqOn (c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe s) μ ν κ ε a)
      (fun z=>ε⁻¹^2 • restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s) z) W:=by
 intro f smooth event s z hz
 have fs:ContDiff ℝ ∞ f:=(contDiff_const (c:=c30rTod5LiftArmScreen a)).add
    ((both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1.const_smul ε)
 have fd:DifferentiableAt ℝ f z:=fs.differentiable (by simp) z
 have germ:Y=ᶠ[𝓝 z] X∘f:=by filter_upwards [W.isOpen.mem_nhds hz] with v hv using event v hv
 have pull:=the_original_physical_tensor_of_a_material_writer_is_read_by_the_true_composed_four_dimensional_jacobian_of_any_genuine_local_recut X Y (c30rGlobalSharpTensor Qe s) f z fd (smooth z hz) germ
 have jac:normalizedRindlerShapeJacobian f z=actualChartJacobian f z:=by
   ext i k;exact (actual_axis_jacobian f z fd i k).symm
 calc
  _=ε⁻¹^2 • actualCoordinatePull f (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) z:=by
     unfold c30rTod6OriginalPhysicalPositiveZoom actualCoordinatePull
     rw [←jac]
  _=ε⁻¹^2 • restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s) z:=congrArg (fun m:Matrix Ix4 Ix4 ℝ=>ε⁻¹^2 • m) pull.symm

-- The original gauge uses the normal only at the point, and the ambient connection only through the genuine metric germ.
private theorem gaugeOfSamePhysicalMetricGerm6 (G B:Cov2)(j n v:V→E)(x:V)
    (same:G=ᶠ[𝓝 (j x)]B)(nv:n x=v x):
    actualGraphImmersionMaximalGauge G j n x=actualGraphImmersionMaximalGauge B j v x:=by
 let z:=j x
 have value:G z=B z:=same.self_of_nhds
 have pp(i k l:Ix4):chartPartial (fun y=>G y i k) z l=chartPartial (fun y=>B y i k) z l:=by
   have e:(fun y=>G y i k)=ᶠ[𝓝 z](fun y=>B y i k):=same.mono (fun y h=>congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m i k) h)
   unfold chartPartial;rw [e.fderiv_eq]
 have ch(a i k:Ix4):christoffel G z a i k=christoffel B z a i k:=by unfold christoffel;simp only [value,pp]
 have conn:chartGamma G (j x)=chartGamma B (j x):=by change chartGamma G z=chartGamma B z;unfold chartGamma;simp only [ch]
 have val:chartB G (j x)=chartB B (j x):=by unfold chartB;rw [show G (j x)=B (j x) from value]
 have hEq:actualGraphImmersionNativeH G j x=actualGraphImmersionNativeH B j x:=by
   ext i k
   change chartB G (j x) (fderiv ℝ j x (endUnitAxis i)) (fderiv ℝ j x (endUnitAxis k))=_
   rw [val];rfl
 simp only [actualGraphImmersionMaximalGauge,hEq,actualGraphImmersionNativeK,
   actualGraphImmersionNativeKField,immersionSecond,val,conn,nv]

/-- This takes the actual scalar root on a whole original material window. The spacetime isometry and the normal are not inputs. All identities returned use the normalized physical X-writer, not a second metric. -/
theorem c30rTod6_the_same_true_compact_zero_measured_in_its_original_positive_Rindler_four_tensor_has_its_own_future_normal_its_full_positive_pressure_and_its_physical_maximal_law
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (A:ActualSpatialMetricAtlas T)(D:ActualFillingNativeADMAtlas A)(P:OpenPartialHomeomorph Q T)(s ν:ℝ)
 (u:T→ᵇℝ)(regular:∀p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)
 (adm:D.pressureAdmissible ν u)(zero:actualFillingCompactADMPhysicalResidual A D ν u=0)
 (nativeLor:∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v w,chartB (D.metricAt ν p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w))
 (X:E→M)(μ η κ ε:ℝ)(ep:0<ε)(a:Ω)(W:Opens E)(time:E→ℝ)(q:E→Q)
 (U:Opens V)(h:V→ℝ)(hs:ContDiffOn ℝ ∞ h U):
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 let f:=fun z:E=>c30rTod5LiftArmScreen a+ε • actualTwoRatioRindlerShape μ η κ z
 let Y:=fun z:E=>(N.product (time z,q z)).val
 let G:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe s) μ η κ ε a
 let j:=actualGraphTiltedRepackImmersion h
 let p:=actualGraphVerticalPhysicalSlope h
 let n:=stationaryGraphNormalCoord G p∘j
 (∀z∈W,MDifferentiableAt STModel STModel X (f z) ∧ Y z=X (f z))→
 (∀p y,p∈P.source→y∈P.source→y∈(extChartAt CutModel p).source→let k:=extChartAt CutModel p
   P y∈(A.chart (P p)).source ∧ A.chart (P p) (P y)=k y ∧ ∀t:ℝ,
   D.metricAt ν (P p) (actualAxisRepack.symm (t,k y))=c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,k y)))→
 (∀z∈W,q z∈P.source ∧ ContDiffAt ℝ ∞ time z ∧ ContMDiffAt STModel CutModel ∞ q z)→
 (∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W)→
 (∀z∈W,IsUnit (G z).det ∧ (G z).transpose=G z ∧
     ∃L:E≃L[ℝ]E,∀v w,chartB G z v w=graphMinkowskiPair (L v) (L w))→
 (∀x∈U,time (j x)=u (P (q (j x))))→
 ∀x∈U,j x∈W→chartB G (j x) (eAxis 0) (eAxis 0)<0→
  0<stationaryGraphPressure G p (j x) ∧ chartB G (j x) (n x) (n x)= -1 ∧
  chartB G (j x) (n x) (eAxis 0)<0 ∧ (∀v,chartB G (j x) (n x) (fderiv ℝ j x v)=0) ∧
  actualGraphImmersionMaximalGauge G j n x=0:=by
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro f Y G j p n chart reg through smooth geo hit x ux wx tim
 let B:=fun z=>ε⁻¹^2 • restMassActualNativeSpacetimeTensorPull Y (c30rGlobalSharpTensor Qe s) z
 have same:EqOn G B W:=c30rTod6_the_literal_material_event_identifies_the_entire_normalized_rindler_metric_with_its_own_stationary_product_pull_on_the_same_open_room Qe X Y μ η κ ε a W (fun z w=>(chart z w).1) (fun z w=>(chart z w).2) s
 have sg: G=ᶠ[𝓝 (j x)]B:=by filter_upwards [W.isOpen.mem_nhds wx] with z hz using same hz
 have vs:G (j x)=B (j x):=same wx
 have bil:chartB G (j x)=chartB B (j x):=by unfold chartB;rw [vs]
 have pr:stationaryGraphPressure G p (j x)=stationaryGraphPressure B p (j x):=by unfold stationaryGraphPressure;rw [vs]
 let nb:=stationaryGraphNormalCoord B p∘j
 have nn:n x=nb x:=by change stationaryGraphNormalCoord G p (j x)=stationaryGraphNormalCoord B p (j x);unfold stationaryGraphNormalCoord;rw [vs,pr]
 have bsm(i k:Ix4):ContDiffOn ℝ ∞ (fun z=>B z i k) W:=
   (smooth i k).congr (fun z hz=>congrArg (fun m:Matrix Ix4 Ix4 ℝ=>m i k) (same hz).symm)
 have localRoot:∀ᶠ y in 𝓝 x,time (j y)=u (P (q (j y))):=by filter_upwards [U.isOpen.mem_nhds ux] with y hy using hit y hy
 obtain ⟨prB,un,fu,orth,eq⟩:=c30rTod6_every_original_solved_compact_positive_sharp_double_supplies_the_entire_geometric_maximal_law_of_its_actual_regular_graph_from_its_own_material_clock_and_its_literal_retained_four_tensor N Qe A D P s ν ε⁻¹ (inv_pos.mpr ep) u regular adm zero nativeLor W time q h x (hs.contDiffAt (U.isOpen.mem_nhds ux)) reg
   (fun z hz=>⟨(through z hz).1,(through z hz).2.1,(through z hz).2.2,by change IsUnit (B z).det;exact (congrArg (fun m:Matrix Ix4 Ix4 ℝ=>IsUnit m.det) (same hz)).mp (geo z hz).1⟩)
   bsm (fun z hz=>by change (B z).transpose=B z;rw [←same hz];exact (geo z hz).2.1) wx localRoot
   (by change ∃L:E≃L[ℝ]E,∀v w,chartB B (j x) v w=graphMinkowskiPair (L v) (L w);rw [←bil];exact (geo _ wx).2.2) (bil ▸ tim)
 exact ⟨by rw [pr];exact prB,by rw [bil,nn];exact un,by rw [bil,nn];exact fu,fun v=>by rw [bil,nn];exact orth v,(gaugeOfSamePhysicalMetricGerm6 G B j n nb x sg nn).trans eq⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_literal_material_event_identifies_the_entire_normalized_rindler_metric_with_its_own_stationary_product_pull_on_the_same_open_room
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_true_compact_zero_measured_in_its_original_positive_Rindler_four_tensor_has_its_own_future_normal_its_full_positive_pressure_and_its_physical_maximal_law
