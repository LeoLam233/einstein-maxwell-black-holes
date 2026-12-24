import C30RSeatEndsTheRegularFourDimensionalMaterialWriterOfAnUntouchedOriginalEndDeterminesItsActualSmoothInvertibleClockAndOrbitCoordinateChangeInsideAnyNativeOldRoomOnItsWholeGermR4
import C30RTod5TheLiteralHarmonicStationaryTubeHasItsOwnInvertibleOriginalReadAndBothPhysicalClockCovectorsR5
import C30RSeatSpin.OriginalPhysicalTheSameSolvedGraphHasExactlyItsCenteredPressureInTheActualTimePreservingHarmonicReceiverR2

/-! The true harmonic chart of the original unit stationary product and the
actual retained chart of the filling differ by one spatial derivative and
the same time leg. The stationary block and the complete metric congruence
are obtained from the very same open spacetime germ. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

private theorem same_actual_time_repack_succ (i : Ix3) :
    actualAxisRepack (eAxis i.succ)=(0,endUnitAxis i) := by
  apply Prod.ext
  · change (eAxis i.succ) 0=0
    simp [eAxis,Ne.symm i.succ_ne_zero]
  · ext j
    change (eAxis i.succ) j.succ=endUnitAxis i j
    simp [eAxis,endUnitAxis,eq_comm]

/-- The four-dimensional Jacobian of an actual time-preserving rechart
has exactly the stationary block of its true spatial differential. -/
theorem c30rTod2_the_same_literal_time_leg_in_the_four_repack_makes_the_exact_stationary_spatial_block
    (f : SpaceModel→SpaceModel) (z : SpaceTimeModel)
    (d : DifferentiableAt ℝ f (actualAxisRepack z).2) :
    let F := fun w : SpaceTimeModel=>actualAxisRepack.symm ((actualAxisRepack w).1,f (actualAxisRepack w).2)
    actualChartJacobian F z=
      actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ f (actualAxisRepack z).2)) := by
  intro F
  let D := fderiv ℝ f (actualAxisRepack z).2
  let a : (ℝ×SpaceModel)→L[ℝ]ℝ := ContinuousLinearMap.fst ℝ ℝ SpaceModel
  let b : (ℝ×SpaceModel)→L[ℝ]SpaceModel := ContinuousLinearMap.snd ℝ ℝ SpaceModel
  let C := actualAxisRepack.symm.toContinuousLinearMap.comp ((a.prod (D.comp b)).comp actualAxisRepack.toContinuousLinearMap)
  have q : HasFDerivAt (fun y : ℝ×SpaceModel=>(y.1,f y.2)) (a.prod (D.comp b)) (actualAxisRepack z) := by
    refine a.hasFDerivAt.prodMk ?_
    exact d.hasFDerivAt.comp (actualAxisRepack z) b.hasFDerivAt
  have qF : HasFDerivAt F C z :=
    actualAxisRepack.symm.toContinuousLinearMap.hasFDerivAt.comp z
      (q.comp z actualAxisRepack.toContinuousLinearMap.hasFDerivAt)
  ext i j
  rw [actual_axis_jacobian F z qF.differentiableAt,qF.fderiv]
  cases j using Fin.cases
  · have col : C (eAxis 0)=eAxis 0 := by
      change actualAxisRepack.symm ((actualAxisRepack (eAxis 0)).1,D (actualAxisRepack (eAxis 0)).2)=_
      rw [actual_axisRepack_axis0,map_zero,←actual_axisRepack_axis0,actualAxisRepack.symm_apply_apply]
    rw [col]
    cases i using Fin.cases <;> simp [eAxis,actualFillingStationaryBlock,Fin.succ_ne_zero]
  · rename_i j
    have col : C (eAxis j.succ)=actualAxisRepack.symm (0,D (endUnitAxis j)) := by
      change actualAxisRepack.symm ((actualAxisRepack (eAxis j.succ)).1,D (actualAxisRepack (eAxis j.succ)).2)=_
      rw [same_actual_time_repack_succ j]
    rw [col]
    cases i using Fin.cases
    · rfl
    · rename_i i
      change (D (endUnitAxis j)) i=actualSpatialTransferMatrix D i j
      exact (actual_spatial_transfer_axis D i j).symm

variable {M S B : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace B]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel B]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [IsManifold CutModel ∞ B]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

set_option maxHeartbeats 950000 in
/-- At the genuine harmonic label q, the actual harmonic receiver of
the same retained physical page is P.symm.trans k. The proof uses the
same original stationary product and all-time metric read of its one
native chart. It yields the frame required by centered pressure, not
merely equivalence of the two norms. -/
theorem c30rTod2_the_same_registered_harmonic_point_earns_the_true_centered_native_four_matrix_congruence
    (N : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H) (unit : N.a=1)
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (P : OpenPartialHomeomorph (C30RBase H) B) (k : OpenPartialHomeomorph (C30RBase H) SpaceModel)
    (s : ℝ) (q : C30RBase H) (qP : q∈P.source) (qK : q∈k.source) (neq : k q≠0) :
    letI := H.actualOrbitChartedSpace
    letI := H.actualOrbitIsManifold
    let E := extChartAt CutModel q
    let y := k q
    let e := P.symm.trans k
    let a := A.chart (P q)
    ContMDiffOn CutModel CutModel ∞ k k.source →
    ContMDiffOn CutModel CutModel ∞ k.symm k.target →
    (∀ r∈P.source,r∈E.source→
      a (P r)=E r ∧ ∀ t : ℝ,
      (F.nativeSharp s).metricAt 0 (P q) (actualAxisRepack.symm (t,E r))=
        c30rGSharpFromOriginal N Qe q s (actualAxisRepack.symm (t,E r))) →
    let X := fun w : SpaceTimeModel=>(restMassActualProductChartRead N.product k 1 w).val
    let G := restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice 0 y)
    let S := a∘e.symm
    let T := actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ S (e (P q))))
    P q∈e.source ∧ e (P q)=y ∧ DifferentiableAt ℝ S (e (P q)) ∧
      IsUnit (actualSpatialTransferMatrix (fderiv ℝ S (e (P q)))).det ∧
      G=T.transpose*(F.nativeSharp s).metricAt 0 (P q)
        (actualFillingNativeADMRead (P q) (a (P q)))*T := by
  letI := H.actualOrbitChartedSpace
  letI := H.actualOrbitIsManifold
  intro E y e a ks ki kept X G U T
  let z := restTimeWrittenSlice 0 y
  let f := E∘k.symm
  let Y : SpaceTimeModel→SpaceTimeModel :=
    fun w=>actualAxisRepack.symm ((actualAxisRepack w).1,f (actualAxisRepack w).2)
  have qE : q∈E.source := mem_extChartAt_source q
  have yK : y∈k.target := k.map_source qK
  have ky : k.symm y=q := k.left_inv qK
  have ay : a (P q)=E q := (kept q qP qE).1
  have ep : P q∈e.source := ⟨P.map_source qP,by change P.symm (P q)∈k.source; rwa [P.left_inv qP]⟩
  have ey : e (P q)=y := by change k (P.symm (P q))=k q; rw [P.left_inv qP]
  have tz : restActualGraphProjection z=y := rest_actual_graph_projection_slice 0 y
  have zk : restActualGraphProjection z∈k.target := tz.symm ▸ yK
  have zk0 : restActualGraphProjection z≠0 := tz.symm ▸ neq
  have hh := c30rTod5_the_real_harmonic_ADM_tube_supplies_its_own_invertible_frame_and_unchanged_original_clock_and_log_covectors
    N k z zk zk0 ks ki
  have Xr : PhysicalRegularAt X z := by
    constructor
    · simpa only [unit,inv_one,X] using hh.1
    · let Z := fun w : SpaceTimeModel=>(restMassActualProductChartRead N.product k N.a⁻¹ w).val
      have ZE : Z=X := by simp only [Z,X,unit,inv_one]
      have bj : Bijective (mfderiv STModel STModel Z z) := hh.2.1
      rw [ZE] at bj
      exact bj.1
  let p (w : SpaceTimeModel) : C30RBase H := k.symm (actualAxisRepack w).2
  let t (w : SpaceTimeModel) := (actualAxisRepack w).1
  have same : X=ᶠ[𝓝 z](fun w : SpaceTimeModel=>(N.product (t w,p w)).val) := by
    filter_upwards [] with w
    change (N.product ((1:ℝ)*w 0,k.symm (restActualGraphProjection w))).val=
      (N.product ((actualAxisRepack w).1,k.symm (actualAxisRepack w).2)).val
    rw [one_mul]
    rfl
  have rpa : actualAxisRepack z=(0,y) := by
    apply Prod.ext
    · exact (rest_time_written_slice_reads 0 y (0:Ix3)).1
    · exact tz
  have pp : p z=q := by change k.symm (actualAxisRepack z).2=q; rw [rpa]; exact ky
  obtain ⟨jSmooth,jRank,_,_,germ⟩ :=
    the_actual_original_regular_end_writer_in_a_retained_region_produces_its_own_smooth_invertible_physical_time_and_orbit_frame_and_the_same_full_raw_metric_germ
      N Qe X t p q z Xr same (pp.symm ▸ qE)
  have kyD : ContMDiffAt CutModel CutModel ∞ k.symm y := ki.contMDiffAt (k.open_target.mem_nhds yK)
  have eD : ContMDiffAt CutModel 𝓘(ℝ,SpaceModel) ∞ E q :=
    contMDiffAt_extChartAt' (by simpa only [E,extChartAt_source] using qE)
  have fD : DifferentiableAt ℝ f y := by
    have d : ContMDiffAt CutModel 𝓘(ℝ,SpaceModel) ∞ E (k.symm y) := ky.symm ▸ eD
    exact (contMDiffAt_iff_contDiffAt.mp (d.comp y kyD)).differentiableAt (by simp)
  have kn : k.symm y∈P.source∩E.source := by
    rw [ky]
    exact ⟨qP,qE⟩
  have ko : IsOpen (P.source∩E.source) := P.open_source.inter (isOpen_extChartAt_source q)
  have ue : U=ᶠ[𝓝 y] f := by
    filter_upwards [kyD.continuousAt.tendsto.eventually (ko.mem_nhds kn)] with w W
    change a (P (k.symm w))=E (k.symm w)
    exact (kept (k.symm w) W.1 W.2).1
  have Udiff : DifferentiableAt ℝ U (e (P q)) := ey.symm ▸ fD.congr_of_eventuallyEq ue
  have jf := c30rTod2_the_same_literal_time_leg_in_the_four_repack_makes_the_exact_stationary_spatial_block
    f z (by rw [rpa]; exact fD)
  change actualChartJacobian Y z=
      actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ f (actualAxisRepack z).2)) at jf
  have J : actualChartJacobian Y z=T := by
    rw [jf,rpa]
    unfold T
    rw [ey,ue.fderiv_eq]
  have Junit : IsUnit (actualSpatialTransferMatrix (fderiv ℝ U (e (P q)))).det := by
    change IsUnit (actualChartJacobian Y z).det at jRank
    rw [J] at jRank
    change IsUnit (actualFillingStationaryBlock
      (actualSpatialTransferMatrix (fderiv ℝ U (e (P q))))).det at jRank
    rwa [actualFilling_stationary_block_determinant] at jRank
  have Yz : Y z=actualAxisRepack.symm (0,E q) := by
    change actualAxisRepack.symm ((actualAxisRepack z).1,E (k.symm (actualAxisRepack z).2))=_
    rw [rpa,ky]
  have met :
      (F.nativeSharp s).metricAt 0 (P q) (actualFillingNativeADMRead (P q) (a (P q)))=
        c30rGSharpFromOriginal N Qe q s (Y z) := by
    rw [Yz]
    change (F.nativeSharp s).metricAt 0 (P q) (actualAxisRepack.symm (0,a (P q)))=_
    rw [ay]
    exact (kept q qP qE).2 0
  have four := (germ s).eq_of_nhds
  change (actualChartJacobian Y z).transpose*c30rGSharpFromOriginal N Qe q s (Y z)*actualChartJacobian Y z=G at four
  rw [J,←met] at four
  exact ⟨ep,ey,Udiff,Junit,four.symm⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_literal_time_leg_in_the_four_repack_makes_the_exact_stationary_spatial_block
#print axioms EMClassification.Tod4.c30rTod2_the_same_registered_harmonic_point_earns_the_true_centered_native_four_matrix_congruence

