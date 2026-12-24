import C30RTod5TheRawOriginalMetricOfEveryActualSignedRoomIsTheLiteralStationaryPullbackByItsOwnTrueOriginalOrbitReaderR2
import C30RTod5AnActualOriginalTimelikeBandVelocityIsExactlyTheLiteralTimeOneVectorInTheSameRetainedNativeChartR4
import C30RTod5TheRealOldAndSwitchMarginsAutomaticallyJoinThroughTheExactInstalledCapToPayTheWholeNativeCausalBandR5
import C30RTod5TheRawOriginalPartOfEachActualSignedSwitchIsExactlyThePhysicalTensorPulledBackByThatSameClockAndChartR3
import C30RSeatHorizontalFuturePaths

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M S T I V Y:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [Fintype I][NormedAddCommGroup V][NormedSpace ℝ V][TopologicalSpace Y][ChartedSpace V Y]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
variable {K:Set (C30RBase H)}{d:K→ℝ}
  {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T (ℝ×ℝ)}
  {L:(ℝ×(ℝ×ℝ))≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{S₀:Set ℝ}
local notation "AY" => 𝓘(ℝ,V)
local notation "IM" => (RModel.prod AY)
local notation "E" => SpaceTimeModel
local notation "DF" => (ActualFillingDouble d)

/-- An actual retained-side timelike curve supplies exactly the time-one
component required by the causal book of the actual doubled filling. The
point of the original curve varies along the chosen angular action while
its literal original quotient depth stays fixed. The physical rank
change keeps that same original timelike tangent timelike for every
allowed parameter, without any assumption on the stationary field. -/
theorem c30rTod5_the_actual_retained_corotating_curve_pays_its_time_one_path_velocity_in_the_same_physical_filling_at_every_actual_parameter
    {N:RestActualOriginalPhysicalEndReceipt H τ}{Qe:ActualNormalizedErnstPotentials H}
    (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₀)
    (old:Bool×C30RBase H)(terminal:T)
    (s:ℝ)(hs:s∈S₀)(physical:s∈Icc (0:ℝ) 1)
    (gap:∀ x∈H.outside,c30rOriginalF H x<1)
    (G:ℝ×Y→DF)(F:StationaryFlow Y)(m:ℝ)(w:ℝ×Y)
    (pd:MDifferentiableAt RModel AY (fun t:ℝ=>F.eval t w.2) 0)
    (eLog:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(depth:ℝ→ℝ)(O:Opens (ℝ×Y))
    (wO:w∈O)
    (read:∀ z∈O,(G z).val.2.val=eLog.symm (depth z.1,z.2))
    (p:Bool×C30RBase H)(X:G w∈R.physicalRoom (.original p)):
    let C:=A.closedWrittenDoubleCover.repackNative L
    let _ : ChartedSpace SpaceModel DF:=C.sameChartedSpace d
    let Z:=W.actualWholePhysicalFill old terminal
    let c:ℝ→M:=fun t=>(N.product (t,eLog.symm (depth w.1,F.eval (-m*t) w.2))).val
    let Y₀:V:=mfderiv RModel AY (fun t:ℝ=>F.eval t w.2) 0 (1:ℝ)
    let v:SpaceModel:=(-m) • mfderiv IM CutModel G w (0,Y₀)
    let u:=actualAxisRepack.symm (1,mfderiv CutModel CutModel (C.chart (.inl p)) (G w) v)
    MDifferentiableAt IM CutModel G w→H.g (c 0) (velocity c 0) (velocity c 0)<0→
      actualFillingPair4 (Z.actualTensor s (.inl p) (C.chart (.inl p) (G w))) u u<0:=by
  intro C cs Z c Y₀ v u gd sign
  letI:ChartedSpace SpaceModel DF:=cs
  letI:IsManifold CutModel ∞ DF:=C.sameDoubleIsManifold d
  let i:C30RTod5SignedFillIndex H T:=.inl p
  let e:=C.chart i
  let writer:=c30rTod5TrueOriginalSpacetimeWriterOfSignedRoom N C i
  have es:G w∈e.source:=X.1
  have ec:e∈IsManifold.maximalAtlas CutModel ∞ DF:=IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨i,rfl⟩
  have raw:=c30rTod5_the_true_raw_positive_side_of_each_signed_room_is_the_original_metric_of_its_actual_stationary_event_writer
    N Qe A L W.native i p.1 p.2 (G w) es es
  let curve : ℝ→ℝ×Y := fun t => (w.1,F.eval (-m*t) w.2)
  have c0:curve 0=w:=by
    change (w.1,F.eval (-m*0) w.2)=w
    rw [mul_zero,F.zero] <;> rfl
  have bcont:Continuous (fun t:ℝ=>-m*t):=by fun_prop
  have cc:ContinuousAt curve 0:=by
    refine continuousAt_const.prodMk ?_
    exact (show ContinuousAt (fun t:ℝ=>F.eval t w.2) ((-m)*0) by
      rw [mul_zero];exact pd.continuousAt).comp bcont.continuousAt
  have gc:ContinuousAt (G∘curve) 0:=
    (show ContinuousAt G (curve 0) by rw [c0];exact gd.continuousAt).comp cc
  have eventuallyChart:∀ᶠ t:ℝ in 𝓝 0,G (curve t)∈e.source:=
    gc (e.open_source.mem_nhds (show G (curve 0)∈e.source by rw [c0];exact es))
  have eq:c=ᶠ[𝓝 0] (writer∘fun t:ℝ=>actualAxisRepack.symm (t,e (G (curve t)))):=by
    filter_upwards [cc (O.isOpen.mem_nhds (c0.symm ▸ wO)),eventuallyChart] with t tt ee
    change (N.product (t,eLog.symm (depth w.1,F.eval (-m*t) w.2))).val =
      (N.product ((actualAxisRepack (actualAxisRepack.symm (t,e (G (curve t))))).1,
        (e.symm (actualAxisRepack (actualAxisRepack.symm (t,e (G (curve t))))).2).val.2.val)).val
    rw [ContinuousLinearEquiv.apply_symm_apply,e.left_inv ee,read _ tt]
  have comp:=c30rTod5_the_original_band_curve_pays_the_actual_native_time_one_tangent_in_its_same_retained_room
    (c30rGlobalSharpTensor Qe s) writer e ec G w.1 w.2 gd F pd m es c raw.1 eq
  have written:Z.actualTensor s i (e (G w))=
      c30rTod5RawFromOneActualOriginalHome N Qe C i p.1 p.2 s (e (G w)):=by
    have val:=(W.physicalRoomBook old terminal).physicalFilling.actual_physical_filling_reads_its_written_home
      s hs (.original p) (G w) X
    exact val
  change actualFillingPair4 (Z.actualTensor s i (e (G w))) u u<0
  have exactRaw := c30rTod5_the_actual_raw_switch_tensor_is_the_pullback_by_its_own_written_stationary_chart
    N Qe A L W.native i p.2 p.1 (G w) s es es
  have inside : c 0∈H.outside:=(N.product (0,eLog.symm (depth w.1,F.eval (-m*0) w.2))).property
  have line: c30rGlobalSharpTensor Qe s (c 0) (velocity c 0) (velocity c 0)<0:=by
    apply c30rGlobalSharpPreservesOriginalTimelike Qe s physical _ (gap (c 0) inside)
    exact sign
  rw [written,exactRaw]
  exact comp.trans_lt line

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_retained_corotating_curve_pays_its_time_one_path_velocity_in_the_same_physical_filling_at_every_actual_parameter
