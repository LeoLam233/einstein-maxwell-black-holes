import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_SMOOTH_LIMIT_GRAPH_POSITIVE_PRESSURE_PAYS_AN_OPEN_AMBIENT_UNIT_NORMAL_DOMAIN
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_TRUE_TILTED_MAXIMAL_LAW_CONSTRUCTS_ITS_UNIT_NORMAL_AND_ORIGINAL_MAXIMAL_GAUGE_R9
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 7400000 in
/-- The elliptic compactness theorem gives positive pressure
on the same limiting graph. The missing open chart of its
ambient true normal is a consequence, not a new hypothesis
in passing from the written PDE to its physical maximality. -/
theorem actualGraph_the_smooth_original_limit_with_its_own_physical_jet_equation_pays_an_ambient_normal_and_true_maximal_gauge
    (G : Cov2) (u : SpaceModel→ℝ) (O : Set SpaceModel) (W : Set SpaceTimeModel)
    (Oo : IsOpen O) (Wo : IsOpen W)
    (uS : ContDiffOn ℝ ∞ u O)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) W)
    (gSym : ∀ y∈W,(G y).transpose=G y) (gDet : ∀ y∈W,(G y).det<0)
    (conn : ∀ y∈W,MetricConnectionAt G y)
    (surf : MapsTo (actualStationaryGraphWrittenInclusion u) O W)
    (V : SpaceTimeModel→SpaceTimeModel) (C : ChartCone G W V) :
    let j := actualStationaryGraphWrittenInclusion u
    let p := actualGraphVerticalPhysicalSlope u
    let N := stationaryGraphNormalCoord G p
    let F := fun i : Ix3=>actualGraphVerticalFrozenJetFlux G i.succ
    (∀ x∈O,0<stationaryGraphPressure G p (j x)) →
    (∀ x∈O,actualGraphTiltedWrittenJetResidual F (actualGraphVerticalOriginalLowerSource G)
      (actualGraphFullJetDisplay u x) (graphCoreHessian u x)=0) →
    (∃ U : Set SpaceTimeModel,IsOpen U∧MapsTo j O U∧ContDiffOn ℝ ∞ N U) ∧
      ∀ x∈O,chartB G (j x) (N (j x)) (N (j x))= -1 ∧
        (∀ v,chartB G (j x) (N (j x)) (fderiv ℝ j x v)=0)∧
        (∀ v : SpaceModel,v≠0→0<endMatrixPair (actualGraphImmersionNativeH G j x) v v) ∧
        actualGraphImmersionMaximalGauge G j (N∘j) x=0 := by
  intro j p N F press Law
  obtain ⟨U,Uo,UW,base,js,positive,_⟩ :=
    actualGraph_the_positive_pressure_of_the_true_limit_owns_its_open_ambient_chart_and_actual_extended_normal
      G u O W Oo Wo uS gS (fun y Y=>(gDet y Y).ne) surf press
  have C' : ChartCone G U V :=
    ⟨(fun y Y=>C.metric y (UW Y)),(fun z Z=>C.spray z (UW Z)),C.continuous.mono UW,
      (fun y Y=>C.time y (UW Y)),(fun y Y=>C.perp y (UW Y))⟩
  obtain ⟨NS,physical⟩ :=
    actualGraph_the_real_tilted_limit_of_the_original_nonstationary_law_gets_maximal_gauge_from_its_own_cone_and_full_jet_room
      G u O U Oo Uo uS (fun i j=>(gS i j).mono UW) (fun y Y=>gSym y (UW Y))
      (fun y Y=>gDet y (UW Y)) (fun y Y=>conn y (UW Y)) base js V C' positive Law
  exact ⟨⟨U,Uo,js,NS⟩,physical⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_the_smooth_original_limit_with_its_own_physical_jet_equation_pays_an_ambient_normal_and_true_maximal_gauge
