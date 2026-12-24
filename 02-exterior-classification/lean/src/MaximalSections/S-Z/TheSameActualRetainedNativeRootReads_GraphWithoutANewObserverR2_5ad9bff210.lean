import C30RTod5TheOriginalFixedAlphaRoofAndAnyOtherTrueBaseUnitNormalOnTheSameThreePhysicalTangentColumnsReadExactlyTheSameAbsoluteKillingLapse
import C30RSeatSpin.OriginalPhysicalTheRetainedNativeComparisonSphereReadsItsSamePhysicalBaseNormalAndLapseR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S B:Type*}[TopologicalSpace M][TopologicalSpace S][TopologicalSpace B]
  [ChartedSpace E M][ChartedSpace V S][ChartedSpace V B]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][IsManifold CutModel ∞ B]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- A literal time-mixed physical graph germ of a retained native
solution suffices to compare its measured stationary lapse. This
requires only the differentiable reparametrization from its physical
orbit, not that its derivative have already been proved onto. -/
theorem c30rTod5_the_native_comparison_lapse_of_the_same_actual_sharp_root_is_exactly_the_base_scale_times_its_true_fixed_alpha_graph_pairing
 (D:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)
 (P:OpenPartialHomeomorph (C30RBase H) B)(p:C30RBase H)(pP:p∈P.source)
 (s:ℝ)(ss:s∈Icc (0:ℝ) 1)(u:B→ℝ)
 (ad:(F.nativeSharp s).pressureAdmissible 0 u)
 (uc:ContDiffOn ℝ 2 (u∘(A.chart (P p)).symm) (A.chart (P p)).target)
 (gap:∀m∈H.outside,c30rOriginalF H m<1)
 (X:E→M)(w:V→ℝ)(x:V)(dx:DifferentiableAt ℝ w x)(R:V→V)(dR:DifferentiableAt ℝ R x)(T:E):
 letI:=H.actualOrbitChartedSpace
 let b:=P p
 let y:=A.chart b b
 let h:=u∘(A.chart b).symm
 let j₀:=actualGraphTiltedRepackImmersion h
 let z₀:=j₀ y
 let G₀:=(F.nativeSharp s).metricAt 0 b
 let price:=actualFillingCenteredNativePressure A (F.nativeSharp s) 0 b h
 let W₀:=c30rSourceRoom D p
 let m:=W₀ z₀
 let L:=c30rTod2OriginalStationaryComparisonL D Qe s (P.symm b)
 let j:=actualGraphTiltedRepackImmersion w
 let z:=j x
 let m':=X z
 let J:=mfderiv NativeSpaceTimeModel STModel X z
 let G:=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)
 let n:=stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope w) z
 y=(extChartAt CutModel p) p→G₀ z₀=c30rGSharpFromOriginal D Qe p s z₀→
 R x=y→(X∘j)=ᶠ[𝓝 x](W₀∘(j₀∘R))→MDifferentiableAt NativeSpaceTimeModel STModel X z→
 (G z).transpose=G z→IsUnit (G z).det→
 (∃K:E≃L[ℝ]E,∀v w,chartB G z v w=graphMinkowskiPair (K v) (K w))→
 0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) z→J T=H.T m'→
 0<price ∧ L^(1/3:ℝ)/Real.sqrt price=(c30rGlobalL Qe s m')^(1/3:ℝ)*|chartB G z n T|:=by
 letI:=H.actualOrbitChartedSpace
 intro b y h j₀ z₀ G₀ price W₀ m L j z m' J G n sameY read sameR event xd sym det lor pr kt
 let J₀:=mfderiv STModel STModel W₀ z₀
 let f₀:=actualFillingNativeGraphSlope A u b
 let n₀:TVec m:=(c30rGlobalL Qe s m)^(-(1/3):ℝ) • J₀ (stationaryGraphNormalCoord G₀ f₀ z₀)
 obtain ⟨mread,pc,_,unit,orth,_,lap⟩:=
   c30rTod2_the_same_retained_native_comparison_height_pays_its_exact_base_normal_and_physical_Killing_lapse_from_its_own_centered_pressure
    D Qe A F P p pP s ss u ad uc gap sameY read
 have yz:y∈(A.chart b).target:=(A.chart b).map_source (A.memSource b)
 have yn:y∈(extChartAt CutModel p).target:=sameY.symm ▸ (extChartAt CutModel p).map_source (mem_extChartAt_source p)
 have inside:c30rInsideSource H p z₀:=by
   change (actualAxisRepack (actualAxisRepack.symm (h y,y))).2∈(extChartAt CutModel p).target
   rwa [ContinuousLinearEquiv.apply_symm_apply]
 have Yd:=((c30rSourceRoomSmooth D p z₀ inside).mdifferentiableAt (by simp)).hasMFDerivAt
 have hh:DifferentiableAt ℝ h y:=(uc.contDiffAt ((A.chart b).open_target.mem_nhds yz)).differentiableAt (by simp)
 have leg (g:V→ℝ) (y:V) (dg:DifferentiableAt ℝ g y):DifferentiableAt ℝ (actualGraphTiltedRepackImmersion g) y:=by
   let φ:V→ℝ×V:=fun v=>(g v,v)
   have φd:DifferentiableAt ℝ φ y:=dg.prodMk differentiableAt_id
   have sd:ContDiffAt ℝ ∞ (actualAxisRepack.symm:ℝ×V→E) (φ y):=actualAxisRepack.symm.contDiff.contDiffAt
   change DifferentiableAt ℝ ((actualAxisRepack.symm:ℝ×V→E)∘φ) y
   exact (sd.differentiableAt (by simp)).comp y φd
 have dj₀:DifferentiableAt ℝ j₀ y:=leg h y hh
 have dj:DifferentiableAt ℝ j x:=leg w x dx
 have e₀:m'=m:=by
   have e: X (j x)=W₀ (j₀ (R x)):=event.self_of_nhds
   rwa [sameR] at e
 have dc₀:HasMFDerivAt CutModel NativeSpaceTimeModel (j₀∘R) x
      ((fderiv ℝ j₀ y).comp (fderiv ℝ R x)):=by
   apply HasFDerivAt.hasMFDerivAt
   have jR:DifferentiableAt ℝ j₀ (R x):=by rw [sameR];exact dj₀
   have jd:=jR.hasFDerivAt.comp x dR.hasFDerivAt
   rw [sameR] at jd
   exact jd
 have dc:HasMFDerivAt CutModel STModel (W₀∘(j₀∘R)) x
      (J₀.comp ((fderiv ℝ j₀ y).comp (fderiv ℝ R x))):=by
   have Yd':HasMFDerivAt NativeSpaceTimeModel STModel W₀ ((j₀∘R) x) J₀:=by
     change HasMFDerivAt NativeSpaceTimeModel STModel W₀ (j₀ (R x)) J₀
     rw [sameR];exact Yd
   exact Yd'.comp x dc₀
 have left:HasMFDerivAt CutModel STModel (X∘j) x (J.comp (fderiv ℝ j x)):=
   xd.hasMFDerivAt.comp x dj.hasFDerivAt.hasMFDerivAt
 have eq:=left.mfderiv.symm.trans (dc.congr_of_eventuallyEq event).mfderiv
 have tang(v:V):J (fderiv ℝ j x v)=J₀ (fderiv ℝ j₀ y (fderiv ℝ R x v)):=
   congrArg (fun A:V→L[ℝ]E=>A v) eq
 have mr:m=(D.product (u b,p)).val:=mread
 have out:m'∈H.outside:=by rw [e₀,mr];exact (D.product (u b,p)).property
 have lp:0<c30rGlobalL Qe s m':=c30rTrueGlobalLPositive Qe s ss m' (gap m' out)
 have up:c30rGlobalBaseTensor Qe s m' n₀ n₀= -1:=by rw [e₀];exact unit
 have op(v:V):c30rGlobalBaseTensor Qe s m' n₀ (J (fderiv ℝ j x v))=0:=by
   rw [e₀,tang]
   exact orth (fderiv ℝ R x v)
 have same:|c30rGlobalBaseTensor Qe s m' n₀ (H.T m')|=(c30rGlobalL Qe s m')^(1/3:ℝ)*|chartB G z n T|:=
   c30rTod5_every_true_base_unit_normal_to_the_same_fixed_alpha_physical_graph_reads_the_same_absolute_lapse_in_its_original_sharp_metric
      Qe s X w x dx T lp sym det lor pr kt n₀ up op
 refine ⟨pc,?_⟩
 have lread:|c30rGlobalBaseTensor Qe s m' n₀ (H.T m')|=L^(1/3:ℝ)/Real.sqrt price:=by
   rw [e₀]
   exact lap
 exact lread.symm.trans same

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_native_comparison_lapse_of_the_same_actual_sharp_root_is_exactly_the_base_scale_times_its_true_fixed_alpha_graph_pairing
