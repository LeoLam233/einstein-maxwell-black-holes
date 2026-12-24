import C30RSeatEndsEachActualUnmodifiedExtremePowerWindowOnTheOriginalOrbitHasBothCurvatureSignsAndItsOwnSmoothRegularFourDimensionalSpacetimeReaderInTheNativeOldChartR2
import C30RSeatEndsARealOpenSetOfSmoothMaterialEventsInAnUnchangedOriginalClockRoomGivesARealOpenSourceForTheNativeFourCoordinateChangeOfTheUncutPowerComparison
import C30RSeatEndsAtEachActualOrbitPointOfItsUncutDegenerateEndAndEveryOriginalStationaryTimeTheFiniteAngularReaderPaysBothTrueCurvaturesAndPressuresAtThatVeryMaterialRadiusR2
import C30RSeatEndsTheRegularFourDimensionalMaterialWriterOfAnUntouchedOriginalEndDeterminesItsActualSmoothInvertibleClockAndOrbitCoordinateChangeInsideAnyNativeOldRoomOnItsWholeGermR4
import C30RSeatEndsTheFourGenuineWritersOfANondegenerateOriginalMaterialMetricHaveIndependentPhysicalColumnsInThatActualSpacetimeAtTheUncutPointR3
import C30RSeatEndsTheSameUncutExtremeEndRetainsBothTruePowerGraphCurvatureSignsAtAllStationaryTimesOnOneFiniteAtlasOfItsOriginalLaunchAnglesAndEverySufficientlySmallIntrinsicRadius
import C30RSeatEndsEachUnchangedRetainedPointOfTheActualExtremeEndHasItsTrueUnitRatioSpacetimeReaderAtItsOwnPhysicalRadiusAndEveryRealTimeOnAnOpenFourRoomOfTheOriginalCollarR2
import C30RSeatEndsOneUniformLateDepthAdmitsTheRealChargedGaussianRadiusAlongTheWholeMovingAngularBodyAtEveryPhysicalStationaryTime
import C30RSeatEndsTheGenuineScaledChargedExtremeEndHasAnExplicitInverseInEachInstalledSignedSwitchChartAndReadsTheSamePhysicalEventOnItsWholePositiveRatioWindowR3
import C30RSeatEndsEveryActualClosedInnerSwitchPointHasItsGenuineSignedPageRatioInOneFixedCompactTimeZeroWindowAndShrinksIntoTheOriginalPhysicalNormalRoomR2
import C30RSeatEndsEveryRealCanonicalClosedSwitchOfTheSameGenuineCofinalDegenerateHorizonHasOneUniformRadiusForTheTrueGraphPressuresAndBothPhysicalPowerBarrierMeanCurvatureSignsR2

namespace EMClassification.C30RSeatEnds
open Tod3.StationaryTransform
open Set Filter Function Topology Tod4 Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]
variable {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
theorem the_retained_charged_extreme_power_window_on_every_real_old_end_point_and_at_every_time_reads_the_exact_regular_original_spacetime_tensor_and_clock_in_its_own_true_spatial_chart_with_an_actual_open_C_infinity_domain
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(e:OpenPartialHomeomorph Q (ℝ×C))
 (V:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(P:StationaryFlow C)
 (σ l η:ℝ)(ep:0<η)(gpos:∀y,0<Γ y)(sg:σ^2=1)(gs:Continuous Γ)(pc:Continuous (fun t:ℝ×C=>P.eval t.1 t.2))
 (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
 (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
 (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,H.flow.eval t (V r v)=V r (v.1+σ*t,P.eval (σ*t) v.2))
 (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=V (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
 [CompactSpace C][IsManifold 𝓘(ℝ,Ω) ∞ C]
 (ps:ContMDiff (RModel.prod 𝓘(ℝ,Ω)) 𝓘(ℝ,Ω) ∞ (fun v:ℝ×C=>P.eval v.1 v.2))
 (es:letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
     ContMDiffOn (RModel.prod 𝓘(ℝ,Ω)) CutModel ∞ e.symm e.target)
 (L p:ℝ)(room:C→Set Ω)(jet:C→Set Ω→ℝ→ℝ→Prop)
 (uniform:ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:C=>chartAt Ω k) (fun _=>univ) room
   (fun k U d m=>OriginalCanonicalUncutExtremePowerPriceAt (fun ε s=>restMassActualNativeSpacetimeTensorPull (originalChargedScaledCorotatingEvent V k Γ Φ ε) (c30rGlobalSharpTensor Qe s)) (Icc (1/2:ℝ) 1 ×ˢU) p L d m) jet):
 ∃(F:Finset C)(δ m₀:ℝ),0<δ ∧ 0<m₀ ∧
 ∀(q:Q)(qe:q∈e.source)(O:Set Q)(oo:IsOpen O)(qo:q∈O)(T:ℝ),
 Real.exp (-(e q).1)<δ → ∃k∈F,
 let old:=(e q).2
 let ε:=Real.exp (-(e q).1)
 let a:=c30rTod5CanonicalTravelSlots
 let c:=chartAt Ω k
 let z:=a.symm (σ*ε*T,(1:ℝ),c (P.eval (σ*T) old))
 let r:=fun w:E=>ε*(a w).2.1
 let t:=fun w:E=>σ*(a w).1/ε
 let y:=fun w:E=>P.eval (-(σ*t w)) (c.symm (a w).2.2)
 let uri:=fun w:E=>(-Real.log (r w),y w)
 let orbit:=fun w:E=>e.symm (uri w)
 let X:=originalChargedScaledCorotatingEvent V k Γ Φ ε
 let slope:=fun (u:ℝ)(w:E)(i:Ix3)=>if i=0 then c30rTod5DegenerateScaledPowerSlope L p u (w 1) else 0
 (∀s∈Icc (0:ℝ) 1,let g:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s);let u:=ε^(1-p)
 (g z).det<0 ∧ 0<stationaryGraphPressure g (slope u) z ∧ 0<stationaryGraphPressure g (slope (-u)) z ∧
 chartVectorDivergence g (stationaryGraphNormalCoord g (slope u)) z≤ -(m₀*u) ∧
 m₀*u≤chartVectorDivergence g (stationaryGraphNormalCoord g (slope (-u))) z) ∧
 t z=T ∧ r z=ε ∧ uri z=e q ∧ orbit z=q ∧ X z=(N.product (T,q)).val ∧
 (∀w:E,HasFDerivAt t ((σ/ε) • axisRead 0) w) ∧ (∀w:E,HasFDerivAt r (ε • axisRead 1) w) ∧
 (PhysicalRegularAt X z ∧
 (letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  ∀p:Q,orbit z∈(extChartAt CutModel p).source→
  let F:=fun w:E=>actualAxisRepack.symm (t w,extChartAt CutModel p (orbit w))
  (∃U:Set E,IsOpen U ∧ z∈U ∧ ContDiffOn ℝ ∞ F U) ∧ ContDiffAt ℝ ∞ F z ∧ IsUnit (actualChartJacobian F z).det ∧
  (∀w:E,actualAxisRepack (F w)=(t w,extChartAt CutModel p (orbit w))) ∧ X=ᶠ[𝓝 z](c30rSourceRoom N p)∘F ∧
  ∀s:ℝ,(fun w:E=>(actualChartJacobian F w).transpose*c30rGSharpFromOriginal N Qe p s (F w)*actualChartJacobian F w)
       =ᶠ[𝓝 z]restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s))) ∧
 ∀ᶠ w in 𝓝 z,orbit w∈O ∧ (a w).2.2∈c.target ∧ 0<r w ∧ l < -Real.log (r w) ∧
   (e (orbit w))=uri w ∧ X w=(N.product (t w,orbit w)).val :=by
 classical
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
 obtain ⟨F,δ,m₀,dp,mp,h⟩:=the_unmodified_extreme_end_furnishes_at_every_genuine_orbit_point_and_all_stationary_times_one_of_its_own_finite_writers_with_its_actual_two_barrier_curvatures_and_an_open_germ_to_the_same_uncut_region N Qe e V Γ Φ P σ l η ep gpos sg gs pc invP invΦ comm flight event L p room jet uniform
 refine ⟨F,δ,m₀,dp,mp,?_⟩
 intro q qe O oo qo T late
 obtain ⟨k,kF,power,tz,rz,uriz,qz,xz,dt,dr,germ⟩:=h q qe O oo qo T late
 refine ⟨k,kF,?_⟩
 intro old ε a c z r t y uri orbit X slope
 have same:X=ᶠ[𝓝 z](fun w:E=>(N.product (t w,orbit w)).val):=germ.mono fun _ hw=>hw.2.2.2.2.2
 have geom:=germ.self_of_nhds
 have εp:0<ε:=Real.exp_pos _
 have rp:0<r z:=by
   have eq:r z=ε:=rz
   rw [eq];exact εp
 have ra:ContDiff ℝ ∞ r:=contDiff_const.mul (contDiff_fst.comp (contDiff_snd.comp a.contDiff))
 have ta:ContDiff ℝ ∞ t:=(contDiff_const.mul (contDiff_fst.comp a.contDiff)).div_const _
 have β:ContDiff ℝ ∞ (fun w:E=>(a w).2.2):=contDiff_snd.comp (contDiff_snd.comp a.contDiff)
 have yc:ContMDiffAt STModel 𝓘(ℝ,Ω) ∞ (fun w:E=>c.symm (a w).2.2) z:=
    ((contMDiffOn_chart_symm (I:=𝓘(ℝ,Ω)) (x:=k)).contMDiffAt (c.open_target.mem_nhds geom.2.1)).comp z β.contDiffAt.contMDiffAt
 have neg:ContDiff ℝ ∞ (fun w:E=> -(σ*t w)):=(contDiff_const.mul ta).neg
 have ym:ContMDiffAt STModel 𝓘(ℝ,Ω) ∞ y z:=ps.contMDiffAt.comp z (neg.contDiffAt.contMDiffAt.prodMk yc)
 have log:ContDiffAt ℝ ∞ (fun w:E=> -Real.log (r w)) z:=((Real.contDiffAt_log.mpr rp.ne').comp z ra.contDiffAt).neg
 have uc:ContMDiffAt STModel (RModel.prod 𝓘(ℝ,Ω)) ∞ uri z:=log.contMDiffAt.prodMk ym
 have uTar:uri z∈e.target:=by
   have eq:uri z=e q:=uriz
   rw [eq];exact e.map_source qe
 have ut:∀ᶠ w in 𝓝 z,uri w∈e.target:=uc.continuousAt.eventually (e.open_target.mem_nhds uTar)
 have genuineSmooth:∀ᶠ w in 𝓝 z,ContMDiffAt STModel STModel ∞ X w:=by
   filter_upwards [germ,ut,same.eventuallyEq_nhds] with w hw heq evt
   have cy:ContMDiffAt STModel 𝓘(ℝ,Ω) ∞ (fun v:E=>c.symm (a v).2.2) w:=
     ((contMDiffOn_chart_symm (I:=𝓘(ℝ,Ω)) (x:=k)).contMDiffAt (c.open_target.mem_nhds hw.2.1)).comp w β.contDiffAt.contMDiffAt
   have yp:ContMDiffAt STModel 𝓘(ℝ,Ω) ∞ y w:=ps.contMDiffAt.comp w (neg.contDiffAt.contMDiffAt.prodMk cy)
   have ld:ContDiffAt ℝ ∞ (fun v:E=> -Real.log (r v)) w:=((Real.contDiffAt_log.mpr hw.2.2.1.ne').comp w ra.contDiffAt).neg
   have uri':ContMDiffAt STModel (RModel.prod 𝓘(ℝ,Ω)) ∞ uri w:=ld.contMDiffAt.prodMk yp
   have orbitSmooth :ContMDiffAt STModel CutModel ∞ orbit w:=(es.contMDiffAt (e.open_target.mem_nhds heq)).comp w uri'
   have node:ContMDiffAt STModel STModel ∞ (fun v:E=>(N.product (t v,orbit v)).val) w:=
     (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).contMDiffAt.comp w
       (N.productSmooth.contMDiffAt.comp w (ta.contDiffAt.contMDiffAt.prodMk orbitSmooth))
   exact node.congr_of_eventuallyEq evt
 have oc:ContMDiffAt STModel CutModel ∞ orbit z:=(es.contMDiffAt (e.open_target.mem_nhds uTar)).comp z uc
 have mc:ContMDiffAt STModel STModel ∞ (fun w:E=>(N.product (t w,orbit w)).val) z:=
   (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).contMDiffAt.comp z
      (N.productSmooth.contMDiffAt.comp z (ta.contDiffAt.contMDiffAt.prodMk oc))
 have rank:(restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe (1:ℝ)) z).det≠0:=ne_of_lt (power 1 ⟨by norm_num,le_rfl⟩).1
 have reg:PhysicalRegularAt X z:=⟨mc.congr_of_eventuallyEq same,
   the_nondegenerate_value_of_the_actual_written_four_tensor_makes_the_same_original_material_map_injective_on_its_own_native_tangent_columns X (c30rGlobalSharpTensor Qe 1) z rank⟩
 refine ⟨power,tz,rz,uriz,qz,xz,dt,dr,⟨reg,?_⟩,germ⟩
 intro p hp
 obtain ⟨U,uopen,uz,uf,_⟩:=a_genuine_neighbourhood_of_smooth_original_retained_spacetime_events_in_the_same_clock_product_has_an_actual_open_spatial_and_time_change_of_class_C_infinity_everywhere N X t orbit p z genuineSmooth same hp
 refine ⟨⟨U,uopen,uz,uf⟩,?_⟩
 exact the_actual_original_regular_end_writer_in_a_retained_region_produces_its_own_smooth_invertible_physical_time_and_orbit_frame_and_the_same_full_raw_metric_germ N Qe X t orbit p z reg same hp
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_retained_charged_extreme_power_window_on_every_real_old_end_point_and_at_every_time_reads_the_exact_regular_original_spacetime_tensor_and_clock_in_its_own_true_spatial_chart_with_an_actual_open_C_infinity_domain
