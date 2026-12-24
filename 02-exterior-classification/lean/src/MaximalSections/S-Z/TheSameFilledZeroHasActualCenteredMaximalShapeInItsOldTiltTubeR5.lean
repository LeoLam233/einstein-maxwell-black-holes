import C30RTod5TheOldFixedFillPaysOneCenteredNativeLorentzTubeAtEachTrueBadOrbitR4
import C30RTod5TheSameFilledKillingLapseReadsEveryNativeChartAtEveryStationaryHeightR3
import C30RLead14WrittenConnectionR2
import C30RLead14MaximalActualWeakR3
import C30RTod5TheUnchangedSharpStationaryMaximalCurrentGivesItsActualCenteredShapeR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B]

/-- A true old stationary maximal zero remains exactly maximal in
the recentered physical chart that will be used for the bad-height
argument. Its actual unit normal is the same vector in the affine
coordinate frame, and its original Killing lapse is unchanged.
The hypothesis is the genuine unprojected filled equation, not a
new maximality property of its translated copy. -/
theorem c30rTod5_the_same_filled_maximal_zero_produces_its_actual_centered_maximal_shape_and_unchanged_physical_normal
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (p : B) (x : SpaceModel) (s t h : ℝ)
    (R : C30RTod5OriginalCenteredOldADMTilt A D p x s) (T : dist t s<R.r)
    (u : B→ℝ)
    (uc : ∀ p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)
    (P : D.pressureAdmissible t u) (Z : actualFillingCompactADMPhysicalResidual A D t u=0) :
    let e := A.chart p
    let w := fun y=>u (e.symm (x+y))-h
    let G₁ := c30rTod5ActualCenteredStationaryMetric (D.metricAt t p) x
    let U := c30rTod5CenteredNativeADMTiltTube s R.r
    let O := ball (0:SpaceModel) (R.r/2)
    let j := actualGraphTiltedRepackImmersion w
    let sl := actualGraphVerticalPhysicalSlope w
    let ν := stationaryGraphNormalCoord G₁ sl
    ContDiffOn ℝ ∞ w O ∧
    ∀ y∈O,(t,j y)∈U ∧ 0<stationaryGraphPressure G₁ sl (j y) ∧
      actualGraphImmersionMaximalGauge G₁ j (ν∘j) y=0 ∧
      ν (j y)=stationaryGraphNormalCoord (D.metricAt t p)
        (actualGraphVerticalPhysicalSlope (u∘e.symm))
        (actualGraphTiltedRepackImmersion (u∘e.symm) (x+y)) ∧
      -chartB G₁ (j y) (ν (j y)) (eAxis 0)=
        actualFillingCenteredNativeLapse A D t (e.symm (x+y)) (u∘(A.chart (e.symm (x+y))).symm) := by
  intro e w G₁ U O j sl ν
  let v := u∘e.symm
  let G := D.metricAt t p
  let S := (fun z : SpaceTimeModel=>(t,z)) ⁻¹' U
  have So : IsOpen S :=
    (c30rTod5_actual_centered_native_ADM_tilt_tube_is_open s R.r).preimage (continuous_const.prodMk continuous_id)
  have yR (y : SpaceModel) (Y : y∈O) : x+y∈e.target := by
    apply R.source
    apply mem_closedBall.mpr
    rw [dist_eq_norm]
    have E : x+y-x=y := by abel
    rw [E]
    have YY : ‖y‖<R.r/2 := by simpa only [dist_zero_right] using mem_ball.mp Y
    exact YY.le
  have surf : MapsTo j O S := by
    intro y Y
    change (t,(actualAxisRepack (j y)).2)∈ball (s,(0:SpaceModel)) R.r
    have Q : (actualAxisRepack (j y)).2=y := by
      simp only [j,actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply]
    rw [Q]
    apply mem_ball.mpr
    change dist ((t,y) : ℝ×SpaceModel) (s,0)<R.r
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨T,(mem_ball.mp Y).trans (half_lt_self R.rp)⟩
  let fixedEvent : SpaceTimeModel→ℝ×SpaceTimeModel := fun z=>(t,z)
  let written (i k : Ix4) : ℝ×SpaceTimeModel→ℝ :=
    fun a=>c30rTod5ActualCenteredStationaryMetric (D.metricAt a.1 p) x a.2 i k
  have GS (i k : Ix4) : ContDiffOn ℝ ∞ (written i k ∘ fixedEvent) S :=
    ContDiffOn.comp (R.jet i k) (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ z=>z)
  have GD (z : SpaceTimeModel) (Z : z∈S) : (G₁ z).det<0 :=
    (R.physical (t,z) Z).2.2.1
  let W : SpaceTimeModel := actualAxisRepack.symm (1,R.v)
  have LOR (z : SpaceTimeModel) (Z : z∈S) : ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ u v,chartB G₁ z u v=graphMinkowskiPair (J u) (J v) :=
    (R.physical (t,z) Z).2.2.2.1
  have WT (z : SpaceTimeModel) (Z : z∈S) : chartB G₁ z W W<0 :=
    (R.physical (t,z) Z).2.2.2.2.1.trans_lt (neg_lt_zero.mpr (sq_pos_of_pos R.dp))
  have stat (y b : ℝ×SpaceModel) :
      G (actualAxisRepack.symm (0,y.2))=G (actualAxisRepack.symm (b.1,y.2)) := by
    simp only [G,ActualFillingNativeADMAtlas.metricAt,ContinuousLinearEquiv.apply_symm_apply]
  have sy (y : SpaceModel) (Y : y∈e.target) :
      (G (actualAxisRepack.symm (0,y))).transpose=G (actualAxisRepack.symm (0,y)) := by
    change (D.metricAt t p (actualFillingNativeADMRead p y)).transpose=
      D.metricAt t p (actualFillingNativeADMRead p y)
    rw [actualFilling_native_ADM_metric_reads_same_spatial_slot]
    unfold actualFillingADMShiftMatrix actualRankMetric
    simp only [one_smul,Matrix.transpose_mul,Matrix.transpose_transpose,D.symmetric p y Y,Matrix.mul_assoc]
  have law (y : SpaceModel) (Y : y∈e.target) :
      ∑ i : Ix3,chartDirectional (endUnitAxis i)
        (actualGraphVerticalFrozenJetFlux G i.succ∘actualGraphFullJetDisplay v) y=0 := by
    let b := e.symm y
    have B : b∈e.source := e.map_target Y
    have eq : actualFillingCompactADMPhysicalResidual A D t u b=0 := congrFun Z b
    have E := c30rLead14_stationary_full_jet_divergence_reads_the_same_compact_ADM_residual
      A D t u (fun p=>(uc p).of_le (by simp)) P p b B
    rw [eq] at E
    change 0=(∑ i : Ix3,chartDirectional (endUnitAxis i)
       (actualGraphVerticalFrozenJetFlux G i.succ∘actualGraphFullJetDisplay v) (e b))/
       actualHorizontalChartDensity (A.metric p) (e b) at E
    rw [e.right_inv Y] at E
    exact (div_eq_zero_iff.mp E.symm).resolve_right (Real.sqrt_pos.mpr (A.metricPositive p y Y)).ne'
  have prOld (y : SpaceModel) (Y : y∈e.target) :
      0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope v) (actualGraphTiltedRepackImmersion v y) := by
    let q := actualGraphTiltedRepackImmersion v y
    let q₀ := actualFillingNativeADMRead p y
    have met : G q=G q₀ := by
      simp only [G,q,q₀,actualGraphTiltedRepackImmersion,ActualFillingNativeADMAtlas.metricAt,
        actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    have slope : actualGraphVerticalPhysicalSlope v q=actualFillingNativeGraphSlope A u p q₀ := by
      rw [show actualGraphVerticalPhysicalSlope v q=(fun i=>fderiv ℝ v y (endUnitAxis i)) from
        c30rLead14_true_tilted_written_slope_at_the_graph v y]
      funext i
      simp only [actualFillingNativeGraphSlope,q₀,actualFillingNativeADMRead,
        ContinuousLinearEquiv.apply_symm_apply,chartDirectional,v,e]
    have original : 0<stationaryGraphPressure G (actualFillingNativeGraphSlope A u p) q₀ := P p y Y
    change 0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope v) q
    unfold stationaryGraphPressure at original ⊢
    rw [met,slope]
    exact original
  have sp : MapsTo (fun y : SpaceModel=>x+y) O e.target := fun y Y=>yR y Y
  have shape := c30rTod5_the_same_sharp_stationary_maximal_current_pays_its_real_centered_shape_and_original_signed_lapse
    G v x h e.target O e.open_target isOpen_ball sp (uc p) (fun y _ b=>stat (0,y) (b,y))
    sy law prOld S So W GS GD LOR WT surf
  refine ⟨shape.1,?_⟩
  intro y Y
  let z := actualGraphTiltedRepackImmersion v (x+y)
  let η := stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope v) z
  have sh := shape.2 y Y
  have signed : -chartB G₁ (j y) (ν (j y)) (eAxis 0)= -chartB G z η (eAxis 0) := sh.2.2.2.2.2
  have lapse := (c30rTod5_the_centered_native_filled_lapse_is_the_measured_same_Killing_lapse_in_every_room_and_every_time_origin
    A D t u (fun q=>(uc q).of_le (by simp)) P p (x+y) (yR y Y) 0).2.1
  have v₀ : (fun b=>u (e.symm b)-0)=v := by funext b; simp only [v,Function.comp_apply,sub_zero]
  change actualFillingCenteredNativeLapse A D t (e.symm (x+y))
      (u∘(A.chart (e.symm (x+y))).symm)=
    -chartB G (actualGraphTiltedRepackImmersion (fun b=>u (e.symm b)-0) (x+y))
      (stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope (fun b=>u (e.symm b)-0))
        (actualGraphTiltedRepackImmersion (fun b=>u (e.symm b)-0) (x+y))) (eAxis 0) at lapse
  rw [v₀] at lapse
  exact ⟨surf Y,sh.1,sh.2.2.2.2.1,sh.2.2.1,signed.trans lapse.symm⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_filled_maximal_zero_produces_its_actual_centered_maximal_shape_and_unchanged_physical_normal
