import C30RTod5OneFixedActualSharpComparisonGraphPaysTheEntireCompactTiltReserveR2
import C30RTod5TheUnchangedSharpStationaryMaximalCurrentGivesItsActualCenteredShapeR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The common reserve and measured angle of the one fixed comparison
clock pay the same varying graph's actual unit normal in a physical
affine tilt. No bound for the stationary derivative of that varying
graph, nor a strict lower bound for its Killing lapse, is part of
this estimate. -/
theorem c30rTod5_the_actual_fixed_sharp_observer_reserve_pays_the_same_finite_graphs_native_tilted_price
    (G : Cov2) (σ : SpaceTimeModel→ℝ) (u : SpaceModel→ℝ)
    (v y : SpaceModel) (U : Set SpaceTimeModel) (Uo : IsOpen U)
    (gc : ∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U)
    (gd : ∀ z∈U,IsUnit (G z).det) (a b C L M δ : ℝ)
    (M0 : 0≤M) (δ0 : 0<δ) :
    let z := c30rLead14OldGraphEvent u y
    let W := actualAxisRepack.symm ((1:ℝ),v)
    let V := graphActualTemporalObserver G σ z
    let n := stationaryGraphNormalCoord G (c30rLead14OldGraphSlope u) z
    z∈U→ContDiffAt ℝ 3 σ z→
    (R : C30RLead14OriginalWeightedReserve G σ z a b C L) →
    (G z).transpose=G z →
    0<stationaryGraphPressure G (c30rLead14OldGraphSlope u) z →
    (∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB G z a b=graphMinkowskiPair (J a) (J b)) →
    chartB G z W W≤ -δ^2 →
    0<fderiv ℝ σ z W →
    0< -chartB G z n V → -chartB G z n V≤M →
    C30RLead14OneActualOldGraphNormalPrice G u v y a
      (Real.sqrt (2*(b+2*(c30rLead14TrueObserverJetConstant a b C L)^2))*M) δ := by
  intro z W V n Z sc R sym P frame tim dfw pf max
  obtain ⟨_,obs,_,_⟩ :=
    c30rLead14_actual_temporal_observer_from_original_axis_reserve G σ U Uo z Z gc gd sc
      a b C L R.a0 R.b0 R.C0 R.L0 R.hL R.invVal R.gFirst R.gSecond R.clockVal R.clockFirst R.clockSecond
  exact c30rTod5_the_true_fixed_comparison_angle_produces_the_original_affine_graph_price
    G σ u v y a b (c30rLead14TrueObserverJetConstant a b C L) M δ M0 δ0
    sym (gd z Z) (R.L0.trans_le R.hL) P frame tim R.gVal (fun i=>R.invVal i i)
    obs dfw pf max

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_fixed_sharp_observer_reserve_pays_the_same_finite_graphs_native_tilted_price
