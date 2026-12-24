import C30RTod6TheSameSolvedPositiveFillingObeysItsFullMaximalEquationInTheActualNormalizedRindlerFourMetricOfItsOwnReconstructedCorotatingRoof
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_PHYSICAL_EXTENDED_GRAPH_NORMAL_IS_FULLY_SMOOTH_THROUGHOUT_ITS_TRUE_PRESSURE_ROOM_R2
import C30RTod6TheGenuineCanonicalMaximalGraphThroughoutTheFullPositiveGravityAngularRoomPaysItsPhysicalTimeVectorAndClockAndUsesOnlyItsActualFutureNormal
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

/-- The central observer is obtained from the *same* native compact zero on its own physical rectangle. Neither a spacetime-normal field nor its differentiability, unit, time orientation or zero mean curvature is supplied. -/
theorem c30rTod6_a_solved_true_compact_filling_whose_own_actual_corotating_roof_fits_the_original_physical_rindler_rectangle_already_pays_its_measured_central_future_angle_without_an_independent_observer_or_maximal_equation
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (A:ActualSpatialMetricAtlas T)(D:ActualFillingNativeADMAtlas A)(P:OpenPartialHomeomorph Q T)(s ν:ℝ)
 (u:T→ᵇℝ)(regular:∀p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)
 (adm:D.pressureAdmissible ν u)(zero:actualFillingCompactADMPhysicalResidual A D ν u=0)
 (nativeLor:∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v w,chartB (D.metricAt ν p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w))
 (X:E→M)(μ η κ ε:ℝ)(ep:0<ε)(a:Ω)(W:Opens E)(time:E→ℝ)(q:E→Q)
 (U:Opens V)(h:V→ℝ)(hs:ContDiffOn ℝ ∞ h U)(B₀ R A₀ m:ℝ)(rp:0<R)(ap:0<A₀):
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
 let K:={x:V| |c30rTod5FiniteComparisonLog R x|≤R ∧ |x 1|≤A₀ ∧ |x 2|≤A₀}
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B₀ R A₀
 K⊆U → (∀x∈K,|h x|≤B₀) → Z⊆W → (∀z∈Z,G z 0 0<0) →
 c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle G B₀ R A₀ m →
 (∀x∈K,0<stationaryGraphPressure G p (j x) ∧ chartB G (j x) (n x) (n x)= -1 ∧
    actualGraphImmersionMaximalGauge G j n x=0) ∧
 ∀x:V,x 0=1→x 1=0→x 2=0→-chartB G (j x) (n x) (graphActualTemporalObserver G (axisRead 0) (j x))≤m:=by
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro f Y G j p n chart reg through smooth geo hit K Z ku height zw timeLine cost
 let π:E→V:=fun z=>(actualAxisRepack z).2
 have πs:ContDiff ℝ ∞ π:=contDiff_snd.comp actualAxisRepack.contDiff
 have πj(x:V):π (j x)=x:=by change (actualAxisRepack (actualAxisRepack.symm (h x,x))).2=x;rw [actualAxisRepack.apply_symm_apply]
 have js:ContDiffOn ℝ ∞ j U:=
   actualAxisRepack.symm.contDiff.comp_contDiffOn (hs.prodMk contDiffOn_id)
 let T:Set E:=(W:Set E)∩(fun z:E=>G z 0 0) ⁻¹' Iio (0:ℝ)
 have top:IsOpen T:=(smooth 0 0).continuousOn.isOpen_inter_preimage W.isOpen isOpen_Iio
 let O:Set V:=(U:Set V)∩j ⁻¹' T
 have op:IsOpen O:=js.continuousOn.isOpen_inter_preimage U.isOpen top
 have incl:O⊆U:=inter_subset_left
 obtain ⟨_,_,_,_,_,_,coordinates,_⟩:=c30rTod5_the_same_smooth_local_maximal_graph_needs_no_height_and_angle_extension_inside_its_actual_positive_ray_box R A₀ rp ap
 have kz(x:V)(hx:x∈K):j x∈Z:=⟨abs_le.mp (height x hx),(coordinates x).mp hx⟩
 have ko:K⊆O:=fun x hx=>⟨ku hx,zw (kz x hx),timeLine _ (kz x hx)⟩
 have ax(z:E):chartB G z (eAxis 0) (eAxis 0)=G z 0 0:=by rw [chartB_eval];simp [eAxis]
 have data(x:V)(ox:x∈O):0<stationaryGraphPressure G p (j x) ∧ chartB G (j x) (n x) (n x)= -1 ∧
    chartB G (j x) (n x) (eAxis 0)<0 ∧ (∀v,chartB G (j x) (n x) (fderiv ℝ j x v)=0) ∧
    actualGraphImmersionMaximalGauge G j n x=0:=
    c30rTod6_the_same_true_compact_zero_measured_in_its_original_positive_Rindler_four_tensor_has_its_own_future_normal_its_full_positive_pressure_and_its_physical_maximal_law N Qe A D P s ν u regular adm zero nativeLor X μ η κ ε ep a W time q U h hs chart reg through smooth geo hit x ox.1 ox.2.1
      (by rw [ax];exact ox.2.2)
 have grad:ContDiffOn ℝ ∞ (fderiv ℝ h) U:=hs.fderiv_of_isOpen U.isOpen (by simp)
 have ps(i:Ix3):ContDiffOn ℝ ∞ (fun z=>p z i) (π ⁻¹' (U:Set V)):=by
   change ContDiffOn ℝ ∞ (fun z:E=>fderiv ℝ h (π z) ((EuclideanSpace.basisFun (Fin 3) ℝ) i)) _
   exact (grad.comp πs.contDiffOn (fun _ hx=>hx)).clm_apply contDiffOn_const
 have toW:j '' O⊆W:=by rintro _ ⟨v,hv,rfl⟩;exact hv.2.1
 have toU:j '' O⊆π ⁻¹' (U:Set V):=by rintro _ ⟨v,hv,rfl⟩;change π (j v)∈U;rw [πj];exact hv.1
 have ns:ContDiffOn ℝ ∞ n O:=by
   let Z':Set E:=j '' O
   have ns':ContDiffOn ℝ ∞ (stationaryGraphNormalCoord G p) Z':=
     actualGraph_the_written_same_normal_is_smooth_on_its_own_bare_positive_pressure_room G p Z'
       (fun i k=>(smooth i k).mono toW) (fun i=>(ps i).mono toU) (fun z hz=>(geo z (toW hz)).1.ne_zero) (by
         rintro _ ⟨v,hv,rfl⟩;exact (data v hv).1)
   exact ns'.comp (js.mono incl) (fun x hx=>Set.mem_image_of_mem j hx)
 constructor
 · intro x hx;have z:=data x (ko hx);exact ⟨z.1,z.2.1,z.2.2.2.2⟩
 · apply cost O h n op ko (hs.mono incl) ns height
   intro x hx;have z:=data x hx;exact ⟨z.2.1,z.2.2.2.1,z.2.2.2.2,z.2.2.1⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_a_solved_true_compact_filling_whose_own_actual_corotating_roof_fits_the_original_physical_rindler_rectangle_already_pays_its_measured_central_future_angle_without_an_independent_observer_or_maximal_equation
