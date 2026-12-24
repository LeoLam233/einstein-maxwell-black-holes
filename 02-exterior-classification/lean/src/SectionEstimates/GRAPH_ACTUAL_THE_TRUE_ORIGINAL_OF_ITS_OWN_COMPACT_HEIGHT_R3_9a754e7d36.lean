import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_COMPACT_STATIONARY_ADM_ZERO_WRITES_ITS_TRUE_FULL_JET_FLUX_WITH_ZERO_TIME_SOURCE_R6
import TOD4_TOD5_GRAPH_ACTUAL_ONE_SMOOTH_COMPACT_ADM_ZERO_GIVES_ITS_OWN_NEARBY_TRUE_HOLDER_ZEROS_WITHOUT_AN_EXTRA_INVERSE_R5
import TOD4_GRAPH_APPENDIX_ACTUAL_SMOOTH_JET_CHAIN_R3
import TOD4_GRAPH_ACTUAL_TILTED_SAME_NONSTATIONARY_EQUATION_LIMIT_R3

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix
open Tod3.SpinClifford Tod3.SpinWeak Tod3.ChartCovariance Tod3.StationaryTransform Tod3.SwitchedFlux
open scoped Topology ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B]

set_option maxHeartbeats 15000000 in
/-- The stationary limit in C30R's closedness argument is not
merely a solution of an auxiliary local regularity equation.
The true nonlinear full-jet law in the original stationary room
is its own physical, *unprojected* compact residual, with the
same positive reference volume density. This identity uses the
very same C² height and its own physical conormal pressure. -/
theorem actualFilling_same_classical_stationary_jet_residual_recovers_its_own_original_unprojected_compact_equation
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (u : B→ℝ)
    (C : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (P : D.pressureAdmissible s u) (p : B) :
    let y := A.chart p p
    let a := u∘(A.chart p).symm
    let G := D.metricAt s p
    actualFillingCompactADMPhysicalResidual A D s u p=
      actualGraphTiltedWrittenJetResidual (fun i : Ix3=>actualGraphVerticalFrozenJetFlux G i.succ)
        (actualGraphVerticalOriginalLowerSource G) (actualGraphFullJetDisplay a y)
        (graphCoreHessian a y)/actualHorizontalChartDensity (A.metric p) y := by
  intro y a G
  let e := A.chart p
  let Ω : Opens SpaceModel := ⟨e.target,e.open_target⟩
  let j := actualStationaryGraphWrittenInclusion a
  let J := actualGraphFullJetDisplay a
  let V : Set SpaceTimeModel := (fun z=>(actualAxisRepack z).2)⁻¹' (Ω : Set SpaceModel)
  let READ := actualFillingNativeADMRead p
  let Q := D.registerSameHeight s u C P
  have Y : y∈Ω := e.map_source (A.memSource p)
  have VC : ContDiff ℝ ∞ (fun z=>(actualAxisRepack z).2) :=
    contDiff_snd.comp actualAxisRepack.contDiff
  have Vo : IsOpen V := Ω.isOpen.preimage VC.continuous
  have st (z : SpaceTimeModel) : G z=G (READ (actualAxisRepack z).2) := by
    simp only [G,READ,actualFillingNativeADMRead,ActualFillingNativeADMAtlas.metricAt,
      ContinuousLinearEquiv.apply_symm_apply]
  have gs (i k : Ix4) : ContDiffOn ℝ ∞ (fun z=>G z i k) V := by
    have h : ContDiffOn ℝ ∞ (fun x=>G (READ x) i k) Ω := Q.metricSmooth p i k
    have loc : MapsTo (fun z : SpaceTimeModel=>(actualAxisRepack z).2) V Ω := fun _ Z=>Z
    exact (h.comp VC.contDiffOn loc).congr
      (fun z _=>congrArg (fun b : Matrix Ix4 Ix4 ℝ=>b i k) (st z))
  have gn (z : SpaceTimeModel) (X : z∈V) : (G z).det<0 := by
    rw [st z]
    exact Q.negative p _ (show (actualAxisRepack z).2∈e.target from X)
  have dC : ContDiffAt ℝ 2 a y := (C p).contDiffAt (e.open_target.mem_nhds Y)
  have aD : DifferentiableAt ℝ a y := dC.differentiableAt (by norm_num)
  have aDD : DifferentiableAt ℝ (fderiv ℝ a) y :=
    (dC.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have jy : (actualAxisRepack (j y)).2=y := by
    simp only [j,actualStationaryGraphWrittenInclusion,ContinuousLinearEquiv.apply_symm_apply]
  have good : j y∈V := by
    change (actualAxisRepack (j y)).2∈Ω
    rwa [jy]
  have lin (z : SpaceTimeModel) : actualGraphVerticalPhysicalSlope a z=actualFillingNativeGraphSlope A u p z := by
    funext i
    exact actualGraph_same_regraph_actual_slope_in_Appendix_axis a (actualAxisRepack z).2 i
  have valP : 0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope a) (j y) := by
    have h : G (j y)=G (READ y) := by rw [st (j y),jy]
    have b : actualGraphVerticalPhysicalSlope a (j y)=actualFillingNativeGraphSlope A u p (READ y) := by
      rw [lin]
      funext i
      change chartDirectional (endUnitAxis i) a (actualAxisRepack (j y)).2=
        chartDirectional (endUnitAxis i) a (actualAxisRepack (actualFillingNativeADMRead p y)).2
      rw [jy,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    unfold stationaryGraphPressure
    rw [h,b]
    exact P p y Y
  obtain ⟨O,JO,fs,_⟩ := actualGraph_the_actual_tilted_height_pays_its_own_positive_jet_room_and_all_genuine_frozen_flux_derivatives
    G V Vo gs gn a y good valP
  let b (i : Ix3) := actualGraphVerticalFrozenJetFlux G i.succ
  let W := actualNativeSpatialVolumeCurrent (A.metric p)
    (actualFillingRegisteredGraphCurrent A (D.metricAt s) actualFillingNativeADMRead
      (actualFillingNativeGraphSlope A u) p)
  have compare (i : Ix3) (x : SpaceModel) (X : x∈Ω) : W x i=b i (J x) := by
    let slope := actualFillingNativeGraphSlope A u p
    let ρ := actualHorizontalChartDensity (A.metric p) x
    have ρ₀ : ρ≠0 := (Real.sqrt_pos.mpr (A.metricPositive p x X)).ne'
    have E : b i (J x)=stationaryGraphSpatialFlux G slope (READ x) i := by
      let k := (J x).2.2
      change actualGraphVerticalFrozenJetFlux G i.succ (x,a x,k)=_
      rw [actualFilling_native_ADM_frozen_flux_is_exactly_independent_of_its_true_height
        A D s p i.succ x k (a x) 0,←actualGraph_frozen_jet_flux_same_true_regraph_slope G a i.succ x 0]
      change chartVolumeDensity G (READ x)*
        stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope a) (READ x) i.succ=_
      simp only [funext lin,stationaryGraphSpatialFlux,slope]
    change ρ*(stationaryGraphSpatialFlux G slope (READ x) i/ρ)=b i (J x)
    rw [E,mul_comm ρ,div_mul_cancel₀ _ ρ₀]
  have Dv : actualSpatialCoordinateDivergence W y=
      actualGraphTiltedWrittenJetResidual b (actualGraphVerticalOriginalLowerSource G) (J y)
        (graphCoreHessian a y) := by
    rw [actualGraphTiltedWrittenJetResidual,
      actualFilling_native_ADM_original_lower_time_source_vanishes_on_the_same_full_jet A D s p,sub_zero]
    unfold actualSpatialCoordinateDivergence
    apply Finset.sum_congr rfl
    intro i _
    have E : (fun x=>W x i)=ᶠ[𝓝 y] b i∘J :=
      (Ω.isOpen.eventually_mem Y).mono (fun x X=>compare i x X)
    change fderiv ℝ (fun x=>W x i) y (endUnitAxis i)=_
    rw [E.fderiv_eq]
    have chain := actualGraph_same_smooth_jet_chain (b i) a y i
      (((fs i.succ).contDiffAt (O.isOpen.mem_nhds JO)).differentiableAt (by simp)) aD aDD
    dsimp only at chain
    rw [←actualGraph_same_regraph_actual_slope_in_Appendix_axis a y i] at chain
    exact chain
  change actualSpatialCoordinateDivergence W y/actualHorizontalChartDensity (A.metric p) y=_
  rw [Dv]

/-- Full pointwise zeros on the same registered physical atlas
are equivalent to the original compact equation. -/
theorem actualFilling_same_admissible_stationary_height_has_its_unprojected_compact_zero_iff_native_full_jet_zero
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (u : B→ℝ)
    (C : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (P : D.pressureAdmissible s u) :
    actualFillingCompactADMPhysicalResidual A D s u=0 ↔
      ∀ p : B,
        let y := A.chart p p
        let h := u∘(A.chart p).symm
        let G := D.metricAt s p
        actualGraphTiltedWrittenJetResidual (fun i : Ix3=>actualGraphVerticalFrozenJetFlux G i.succ)
          (actualGraphVerticalOriginalLowerSource G) (actualGraphFullJetDisplay h y)
          (graphCoreHessian h y)=0 := by
  constructor
  · intro Z p
    have E := actualFilling_same_classical_stationary_jet_residual_recovers_its_own_original_unprojected_compact_equation
      A D s u C P p
    rw [Z,Pi.zero_apply] at E
    have pos := Real.sqrt_pos.mpr (A.metricPositive p _ ((A.chart p).map_source (A.memSource p)))
    exact (div_eq_zero_iff.mp E.symm).resolve_right pos.ne'
  · intro Z
    funext p
    rw [actualFilling_same_classical_stationary_jet_residual_recovers_its_own_original_unprojected_compact_equation
      A D s u C P p,Z p,zero_div,Pi.zero_apply]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualFilling_same_classical_stationary_jet_residual_recovers_its_own_original_unprojected_compact_equation
#print axioms EMClassification.Tod4.actualFilling_same_admissible_stationary_height_has_its_unprojected_compact_zero_iff_native_full_jet_zero
