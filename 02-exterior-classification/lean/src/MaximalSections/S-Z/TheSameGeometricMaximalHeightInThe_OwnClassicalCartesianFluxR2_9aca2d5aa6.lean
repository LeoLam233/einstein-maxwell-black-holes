import C30RTod5TheSameNativeStationaryCartesianFluxAndItsTrueAffineDilationShareTheirUnweightedMaximalEquationR2
import C30RTod6TheActualFutureNormalOfTheSmoothTiltedFiniteGraphTransfersItsOwnZeroMaximalGaugeIntoTheNonstationarySpacetimeDivergenceWithoutAnExtraExtension
import C30RTod6TheGenuineClassicalNonstationaryGraphPaysTheWholeWeakTestWithItsPhysicalLowerTermOnItsOwnPositivePressureRoom

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap TopologicalSpace
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford C30RSeatEnds
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ

/-- The written zero-order term is literally zero when the actual coordinates
are stationary. This assertion is used only after writing the original
equation in those coordinates. -/
theorem c30rTod5_the_full_jet_time_source_is_zero_for_the_actual_stationary_cartesian_matrix
    (B:V→Mat)(a:ActualGraphFullJet):
    actualGraphVerticalOriginalLowerSource (fun z:E=>B (actualAxisRepack z).2) a=0:=by
  let G:Cov2:=fun z=>B (actualAxisRepack z).2
  have d(i:Ix4):actualGraphVerticalFrozenJetTimeSource G i a=0:=by
    have eq:(fun t:ℝ=>actualGraphVerticalFrozenJetFlux G i (a.1,t,a.2.2))=
        (fun _:ℝ=>actualGraphVerticalFrozenJetFlux G i (a.1,0,a.2.2)):=by
      funext t
      unfold actualGraphVerticalFrozenJetFlux actualGraphVerticalPhysicalFlux chartVolumeDensity
        stationaryGraphNormalCoord stationaryGraphPressure G
      simp only [actualAxisRepack.apply_symm_apply] <;> rfl
    rw [actualGraphVerticalFrozenJetTimeSource,eq]
    exact congrArg (fun L:ℝ→L[ℝ]ℝ=>L 1)
      (hasFDerivAt_const (c:=actualGraphVerticalFrozenJetFlux G i (a.1,0,a.2.2)) a.2.1).fderiv
  change actualGraphVerticalOriginalLowerSource G a=0
  simp only [actualGraphVerticalOriginalLowerSource,d,zero_mul,Finset.sum_const_zero,sub_zero]

/-- Only the same graph with its actual positive pressure and geometric
maximality is used. The resulting Cartesian flux is the exact coordinate
density, not a linearized maximal equation or a new stationary graph. -/
theorem c30rTod5_the_actual_geometric_stationary_harmonic_height_satisfies_its_original_classical_cartesian_flux_law
    (B:V→Mat)(h:V→ℝ)(O:Opens V)(W:Opens E):
    let G:Cov2:=fun z=>B (actualAxisRepack z).2
    let j:=actualGraphTiltedRepackImmersion h
    let n:=stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h)∘j
    (∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W)→
    (∀z∈W,(G z).det<0)→(∀z∈W,(G z).transpose=G z)→
    (∀z∈W,∃L:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (L u) (L v))→
    ContDiffOn ℝ ∞ h O→MapsTo j O W→
    (∀x∈O,0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) (j x) ∧
      (∀v,chartB G (j x) (n x) (fderiv ℝ j x v)=0) ∧ actualGraphImmersionMaximalGauge G j n x=0)→
    let F:=c30rTod5OldHarmonicCartesianFlux B
    (∀x∈O,∀i,DifferentiableAt ℝ (fun y=>F i (y,actualGraphSpatialLiftSlope h y)) x) ∧
    ∀x∈O,(∑i:Ix3,graphDir (endUnitAxis i) (fun y=>F i (y,actualGraphSpatialLiftSlope h y)) x)=0:=by
  intro G j n gs gd gy lor hs hits own F
  have div:=c30rTod6_the_same_original_finite_graph_normal_and_geometric_zero_gauge_pay_the_spacetime_divergence_of_its_own_explicit_extension_on_the_entire_positive_half
    G h O W gs gd gy lor (hs.of_le (by simp)) hits (fun x X=>(own x X).1)
    (fun x X=>(own x X).2.1) (fun x X=>(own x X).2.2)
  have law:=
    (c30rTod6_the_same_original_normal_with_zero_spacetime_divergence_gives_the_full_nonstationary_graph_equation_and_the_compact_weak_test_in_its_own_chart
      G h O W gs gd gy (hs.of_le (by simp)) hits (fun x X=>(own x X).1) div).1
  have Fj(i:Ix3):(fun y=>F i (y,actualGraphSpatialLiftSlope h y))=
      (actualGraphVerticalFrozenJetFlux G i.succ)∘actualGraphFullJetDisplay h:=by
    funext y
    change c30rTod5OldHarmonicCartesianFlux B i (y,actualGraphSpatialLiftSlope h y)=_
    rw [c30rTod5_the_cartesian_flux_is_the_literally_same_frozen_stationary_full_jet]
    rfl
  refine ⟨?_,?_⟩
  · intro x X i
    rw [Fj]
    obtain ⟨T,xT,flux,_⟩:=actualGraph_the_actual_tilted_height_pays_its_own_positive_jet_room_and_all_genuine_frozen_flux_derivatives
      G W W.isOpen gs gd h x (hits X) (own x X).1
    have jets:=actualGraph_true_jet_C1_of_original_C2 O h (hs.of_le (by simp))
    exact (((flux i.succ).contDiffAt (T.isOpen.mem_nhds xT)).differentiableAt (by simp)).comp x
      ((jets.contDiffAt (O.isOpen.mem_nhds X)).differentiableAt (by simp))
  · intro x X
    simp_rw [Fj]
    have v:=law x X
    change (∑i:Ix3,graphDir (endUnitAxis i) ((actualGraphVerticalFrozenJetFlux G i.succ)∘actualGraphFullJetDisplay h) x)=
      actualGraphVerticalOriginalLowerSource G (actualGraphFullJetDisplay h x) at v
    exact v.trans (c30rTod5_the_full_jet_time_source_is_zero_for_the_actual_stationary_cartesian_matrix B _)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_geometric_stationary_harmonic_height_satisfies_its_original_classical_cartesian_flux_law
