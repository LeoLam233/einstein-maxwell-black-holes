import C30RTod5JointPhysicalADMAtlas
import C30RTod5GermLocalMetricConnectionR2
import C30RTod5OriginalNormalOrientationR2
import C30RLead14RealADMResidualReconstructionR2
import C30RLead14NativeFiniteOldPriceR2
import C30RLead14MaximalActualWeakR3
import C30RLead14CompactWeightedR2

namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section

variable {B : Type*} [TopologicalSpace B]

-- These are explicitly identified through the original native readers
-- below.  No tactic needs to unfold the entire dependent metric book.
attribute [local irreducible] chartB actualFillingPair4 actualFillingCompactADMPhysicalResidual
  actualGraphImmersionMaximalGauge actualGraphFullJetDisplay stationaryGraphNormalCoord
  ActualFillingNativeADMAtlas.metricAt actualFillingADMShiftMatrix actualRankMetric actualRankA rankTerm

set_option diagnostics true in
/-- The original unprojected equation on the actual filled book
pays the genuine old immersion and its own normal in each chart.
The unit normal is still the one raised from the graph's defining
covector, not another direction chosen for the following tilt. -/
theorem c30rTod5_the_filled_stationary_residual_pays_the_same_true_normal_and_maximal_immersion
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A) (s : ℝ)
    (u : B→ℝ) (uc : ∀ p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)
    (press : D.pressureAdmissible s u) (eq : actualFillingCompactADMPhysicalResidual A D s u=0)
    (Lor : ∀ s p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt s p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (time : ∀ p y,y∈(A.chart p).target→((D.metricAt s p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (p : B) :
    let U := (A.chart p).target
    let G := D.metricAt s p
    let w := u∘(A.chart p).symm
    let j := actualGraphTiltedRepackImmersion w
    let ν := stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope w)
    (∀ y∈U,0<actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay w y)) ∧
    ∃ O : Set SpaceTimeModel,IsOpen O ∧ MapsTo j U O ∧ ContDiffOn ℝ ∞ ν O ∧
      (∀ y∈U,chartB G (j y) (ν (j y)) (ν (j y))= -1 ∧
        (∀ v,chartB G (j y) (ν (j y)) (fderiv ℝ j y v)=0) ∧
        (∀ a : SpaceModel,a≠0→0<endMatrixPair (actualGraphImmersionNativeH G j y) a a) ∧
        actualGraphImmersionMaximalGauge G j (ν∘j) y=0) := by
  intro U G w j ν
  let W := (fun z : SpaceTimeModel=>(actualAxisRepack z).2) ⁻¹' U
  let σ : SpaceTimeModel→ℝ := axisRead 0
  let V := graphActualTemporalObserver G σ
  let F : Ix3→ActualGraphFullJet→ℝ := fun i=>actualGraphVerticalFrozenJetFlux G i.succ
  let J := actualGraphFullJetDisplay w
  let L := actualGraphVerticalOriginalLowerSource G
  have uo : IsOpen U := (A.chart p).open_target
  have wo : IsOpen W := uo.preimage (continuous_snd.comp actualAxisRepack.continuous)
  have wd (z : SpaceTimeModel) : z∈W ↔ (s,z)∈C30RLead14ActualStationaryChartRoom A p := Iff.rfl
  obtain ⟨Ao,gs,gd,gSym,gL⟩ := c30rLead14_entire_same_real_ADM_family_has_its_joint_physical_rooms A D Lor p
  have gs' (i l : Ix4) : ContDiffOn ℝ ∞ (fun z=>G z i l) W :=
    (gs i l).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ S=>(wd _).1 S)
  have gd' (z : SpaceTimeModel) (Z : z∈W) : (G z).det<0 := gd _ ((wd z).1 Z)
  have Dg (z : SpaceTimeModel) (Z : z∈W) : IsUnit (G z).det :=
    isUnit_iff_ne_zero.mpr (gd' z Z).ne
  have sym (z : SpaceTimeModel) (Z : z∈W) : (G z).transpose=G z := gSym _ ((wd _).1 Z)
  have frame (z : SpaceTimeModel) (Z : z∈W) : ∃ K : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB G z a b=graphMinkowskiPair (K a) (K b) := by
    obtain ⟨K,KK⟩ := gL _ ((wd _).1 Z)
    exact ⟨K,fun a b=>(c30rLead14_same_old_metric_pair_as_its_true_bilinear_operator G z a b (sym z Z)).symm.trans (KK a b)⟩
  have stat (z : SpaceTimeModel) : G z=G (actualFillingNativeADMRead p (actualAxisRepack z).2) := by
    simp only [G,ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,
      ContinuousLinearEquiv.apply_symm_apply]
  trace "original metric registered, before temporal observer"
  have Qt (z : SpaceTimeModel) (Z : z∈W) : 0<graphActualClockSquare G σ z := by
    change 0<graphActualClockSquare G (axisRead 0) z
    rw [c30rLead14_written_time_axis_square_is_the_true_inverse_slot,stat z]
    exact neg_pos.mpr (time p _ Z)
  have vc : ContinuousOn V W := (c30rLead14_actual_clock_observer_is_smooth_where_temporal
    G σ W wo gs' Dg (axisRead 0).contDiff.contDiffOn Qt).continuousOn
  have vtime (z : SpaceTimeModel) (Z : z∈W) : chartB G z (V z) (V z)<0 := by
    rw [show V=graphActualTemporalObserver G σ from rfl,actualGraph_temporalObserver_unit G σ z (Dg z Z) (Qt z Z)]
    norm_num
  obtain ⟨C,conn⟩ := c30rTod5_the_real_native_open_physical_lorentz_chart_has_its_own_local_geodesic_cone
    G W wo gs' (fun z Z=>(gd' z Z).ne) sym frame V vc vtime
  have jmaps : MapsTo j U W := by
    intro y Y
    change (actualAxisRepack (actualAxisRepack.symm (w y,y))).2∈U
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using Y
  have mp (z : SpaceTimeModel) (i : Ix3) :
      actualGraphVerticalPhysicalSlope w z i=actualFillingNativeGraphSlope A u p z i := by
    change (horizonWrittenDualVector (fderiv ℝ w (actualAxisRepack z).2)) i=
      (fderiv ℝ w (actualAxisRepack z).2) (endUnitAxis i)
    unfold horizonWrittenDualVector
    rw [endUnitAxis_basis]
  trace "same Lorentz connection registered, before pressure transport"
  have Pr (y : SpaceModel) (Y : y∈U) :
      0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) (j y) := by
    have ze : G (j y)=G (actualFillingNativeADMRead p y) := by
      rw [stat (j y)]
      simp only [j,actualGraphTiltedRepackImmersion,ContinuousLinearEquiv.apply_symm_apply]
    have sl (i : Ix3) :
        actualGraphVerticalPhysicalSlope w (j y) i=
          actualFillingNativeGraphSlope A u p (actualFillingNativeADMRead p y) i := by
      rw [mp]
      simp only [actualFillingNativeGraphSlope,actualFillingNativeADMRead,j,actualGraphTiltedRepackImmersion,
        ContinuousLinearEquiv.apply_symm_apply]
    have E := press p y Y
    change 0<stationaryGraphPressure G (actualFillingNativeGraphSlope A u p) (actualFillingNativeADMRead p y) at E
    unfold stationaryGraphPressure at E ⊢
    simpa only [ze,sl] using E
  trace "actual normal pressure transported, before divergence"
  have div (y : SpaceModel) (Y : y∈U) :
      (∑ i : Ix3,chartDirectional (endUnitAxis i) (F i∘J) y)=0 := by
    let x := (A.chart p).symm y
    have xS : x∈(A.chart p).source := (A.chart p).symm.map_source Y
    have read : A.chart p x=y := (A.chart p).right_inv Y
    have Q := c30rLead14_stationary_full_jet_divergence_reads_the_same_compact_ADM_residual
      A D s u (fun p=>(uc p).of_le (by simp)) press p x xS
    have ez : actualFillingCompactADMPhysicalResidual A D s u x=0 := congrFun eq x
    change actualFillingCompactADMPhysicalResidual A D s u x=
      (∑ i : Ix3,chartDirectional (endUnitAxis i) (F i∘J) (A.chart p x))/
        actualHorizontalChartDensity (A.metric p) (A.chart p x) at Q
    rw [ez,read] at Q
    exact (div_eq_zero_iff.mp Q.symm).resolve_right (Real.sqrt_pos.mpr (A.metricPositive p y Y)).ne'
  trace "actual compact divergence registered, before maximal residual"
  have res (y : SpaceModel) (Y : y∈U) :
      actualGraphTiltedWrittenJetResidual F L (J y) (graphCoreHessian w y)=0 := by
    have X := (uc p).contDiffAt (uo.mem_nhds Y)
    have u₁ : DifferentiableAt ℝ w y := X.differentiableAt (by simp)
    have u₂ : DifferentiableAt ℝ (fderiv ℝ w) y := (X.fderiv_right (m:=1) (by simp)).differentiableAt (by simp)
    obtain ⟨O,hO,hF,hL⟩ :=
      actualGraph_the_actual_tilted_height_pays_its_own_positive_jet_room_and_all_genuine_frozen_flux_derivatives
        G W wo gs' gd' w y (jmaps Y) (Pr y Y)
    have fD (i : Ix3) : DifferentiableAt ℝ (F i) (J y) :=
      ((hF i.succ).contDiffAt (O.isOpen.mem_nhds hO)).differentiableAt (by simp)
    rw [actualGraph_true_tilted_jet_residual_reads_original_nonstationary_equation F L w y u₁ u₂ fD,div y Y]
    have z : L (J y)=0 := actualFilling_native_ADM_original_lower_time_source_vanishes_on_the_same_full_jet A D s p (J y)
    rw [z,sub_zero]
  obtain ⟨⟨O,Oo,Omap,νs⟩,B⟩ :=
    actualGraph_the_smooth_original_limit_with_its_own_physical_jet_equation_pays_an_ambient_normal_and_true_maximal_gauge
      G w U W uo wo (uc p) gs' sym gd' conn jmaps V C Pr res
  have Pnative (y : SpaceModel) (Y : y∈U) :
      0<actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay w y) := by
    have read : (actualAxisRepack (j y)).2=y := by
      change (actualAxisRepack (actualAxisRepack.symm (w y,y))).2=y
      rw [ContinuousLinearEquiv.apply_symm_apply]
    have event : actualGraphNativeFullJetEvent (actualGraphFullJetDisplay w y)=j y := by
      unfold actualGraphNativeFullJetEvent actualGraphFullJetDisplay j actualGraphTiltedRepackImmersion
      rfl
    have slopes (i : Ix3) : actualGraphVerticalPhysicalSlope w (j y) i=(actualGraphFullJetDisplay w y).2.2 i := by
      unfold actualGraphVerticalPhysicalSlope
      rw [read]
      unfold actualGraphFullJetDisplay
      rfl
    have press := Pr y Y
    rw [actualGraphNativeFullJetPressure,event]
    unfold stationaryGraphPressure at press ⊢
    simpa only [slopes] using press
  exact ⟨Pnative,O,Oo,Omap,νs,B⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_filled_stationary_residual_pays_the_same_true_normal_and_maximal_immersion
