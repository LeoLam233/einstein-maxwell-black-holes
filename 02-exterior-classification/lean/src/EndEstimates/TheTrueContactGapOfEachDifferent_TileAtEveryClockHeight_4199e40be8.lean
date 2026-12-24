import C30RSeatSpin.OriginalPhysicalTheSameRetainedFilledContactSequenceSelectsOneActualNativeReferenceHeightWithUniformPositiveComparisonPressure
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- The actual root on a possibly different compactification pays the
pressure/contact of every true original receiving tile at every real time.
Neither chart has to be centered at the point, and only the germ of the same
true height is transferred. The identity applies at arbitrary later centers
of a compact proof tube, not just at the simulation's zero-time basepoint. -/
theorem c30rTod6_an_existing_moving_filling_root_pays_exactly_the_original_contact_inequality_and_true_pressure_everywhere_in_a_retained_tile_at_its_own_or_any_time
    (D:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    {B:Type*}[TopologicalSpace B](A:ActualSpatialMetricAtlas B)(F:C30RTod5ActualSameFillingSharpFamily A)
    (L:ℝ→B→ℝ)(s:ℝ)(u:B→ℝ)(uc:∀k,ContDiffOn ℝ 2 (u∘(A.chart k).symm) (A.chart k).target)
    (pos:(F.nativeSharp s).pressureAdmissible 0 u)(p:C30RBase H)(k:B)(y:SpaceModel)(Y:y∈(A.chart k).target)
    (h:SpaceModel→ℝ)(same:h=ᶠ[𝓝 y] u∘(A.chart k).symm)(t:ℝ):
    let x:=(A.chart k).symm y
    let z:=actualAxisRepack.symm (t,y)
    let g:=c30rGSharpFromOriginal D Q p s
    let pr:=stationaryGraphPressure g (c30rHeightSlope h) z
    F.G s k y=g z → L s x=c30rSourceL D Q p s z →
    pr=actualFillingCenteredNativePressure A (F.nativeSharp s) 0 x (u∘(A.chart x).symm) ∧
    0<pr ∧ (0≤(1+s)^4/4-(1-s^2)*(c30rSourceL D Q p s z)^((2:ℝ)/3)/pr ↔
       0≤c30rTod5NativeSharpContactGap F L s u x):=by
  intro x z g pr metric scale
  let g':=(F.nativeSharp s).metricAt 0 k
  let hu:=u∘(A.chart k).symm
  let θ:=c30rTod5TrueComparisonClock hu 0
  have yz:(actualAxisRepack z).2=y:=by simp only [z,ContinuousLinearEquiv.apply_symm_apply]
  have dz:(DifferentiableAt ℝ hu (actualAxisRepack z).2):=by
    rw [yz]
    exact ((uc k).contDiffAt ((A.chart k).open_target.mem_nhds Y)).differentiableAt (by simp)
  have slope:c30rHeightSlope h z = c30rHeightSlope hu z:=by
    funext i
    change fderiv ℝ h (actualAxisRepack z).2 (endUnitAxis i)=fderiv ℝ hu (actualAxisRepack z).2 (endUnitAxis i)
    rw [yz,same.fderiv_eq]
  have val:g' z=F.G s k y:=by
    change actualFillingADMShiftMatrix ((F.nativeSharp s).metric k (actualAxisRepack z).2)
      ((F.nativeSharp s).shift k (actualAxisRepack z).2) 0=F.G s k y
    rw [yz]
    simpa only [F.nativeSharpReadsAllOriginalMetricSlots,ActualFillingNativeADMAtlas.metricAt,
      actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply] using F.nativeSharpReadsAllOriginalMetricSlots s 0 k y
  have sym:((g z)⁻¹).transpose=(g z)⁻¹:=by
    rw [Matrix.transpose_nonsing_inv,c30rPhysicalSharp_symmetric D Q p s z]
  have q:=c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height hu 0 z dz
  have epr:pr=graphActualClockSquare g θ z:=by
    change stationaryGraphPressure g (c30rHeightSlope h) z=_
    rw [actualFilling_true_pressure_same_full_conormal_quadratic _ _ _ sym,slope]
    unfold graphActualClockSquare graphActualClockGradient
    change _= -(∑i,graphActualClockCovector (c30rTod5TrueComparisonClock hu 0) z i *
      (WithLp.toLp 2 ((g z)⁻¹ *ᵥ graphActualClockCovector (c30rTod5TrueComparisonClock hu 0) z)) i)
    rw [q]
    rfl
  have raw:graphActualClockSquare g θ z=graphActualClockSquare g' θ z:=by
    unfold graphActualClockSquare graphActualClockGradient
    rw [val,metric]
  have paired:=c30rTod5_the_fixed_comparison_clocks_actual_pressure_is_the_same_centered_native_pressure_at_every_height_and_every_chart
    A (F.nativeSharp s) 0 u uc k y Y 0 t
  have eq:pr=actualFillingCenteredNativePressure A (F.nativeSharp s) 0 x (u∘(A.chart x).symm):=
    (epr.trans raw).trans paired
  refine ⟨eq,eq.symm ▸ pos x (A.chart x x) ((A.chart x).map_source (A.memSource x)),?_⟩
  unfold c30rTod5NativeSharpContactGap
  rw [eq,scale]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_an_existing_moving_filling_root_pays_exactly_the_original_contact_inequality_and_true_pressure_everywhere_in_a_retained_tile_at_its_own_or_any_time
