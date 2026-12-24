import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_HEIGHT_PRESSURE_OPEN_R3
import TOD4_TOD5_GRAPH_ACTUAL_EACH_TRUE_TILTED_HEIGHT_HAS_ITS_OWN_OPEN_POSITIVE_JET_FOR_THE_FULL_PHYSICAL_FLUX_R6
import TOD4_GRAPH_ACTUAL_VERTICAL_CLASSICAL_DIV_TO_APPENDIX_TEST_R2
import TOD4_GRAPH_APPENDIX_ACTUAL_NONLINEAR_FIRST_WORD_LAW

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix MeasureTheory
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak EMClassification.Tod3.ChartCovariance
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B]

/-- The physical stationary room depends on its original spatial
coordinate but not on its height. This statement fixes both the
true angle and the full graph slope while differentiating time. -/
theorem actualFilling_native_ADM_frozen_flux_is_exactly_independent_of_its_true_height
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A) (s : ℝ)
    (p : B) (i : Ix4) (y : SpaceModel) (k : SpaceModel) (a b : ℝ) :
    actualGraphVerticalFrozenJetFlux (D.metricAt s p) i (y,a,k)=
      actualGraphVerticalFrozenJetFlux (D.metricAt s p) i (y,b,k) := by
  simp only [actualGraphVerticalFrozenJetFlux,actualGraphVerticalPhysicalFlux,chartVolumeDensity,
    stationaryGraphNormalCoord,stationaryGraphPressure,ActualFillingNativeADMAtlas.metricAt,
    ContinuousLinearEquiv.apply_symm_apply]

theorem actualFilling_native_ADM_original_lower_time_source_vanishes_on_the_same_full_jet
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A) (s : ℝ)
    (p : B) (J : ActualGraphFullJet) :
    actualGraphVerticalOriginalLowerSource (D.metricAt s p) J=0 := by
  have t (i : Ix4) : actualGraphVerticalFrozenJetTimeSource (D.metricAt s p) i J=0 := by
    have q : (fun h : ℝ=>actualGraphVerticalFrozenJetFlux (D.metricAt s p) i (J.1,h,J.2.2))=
        (fun _ : ℝ=>actualGraphVerticalFrozenJetFlux (D.metricAt s p) i (J.1,0,J.2.2)) :=
      funext (fun h=>actualFilling_native_ADM_frozen_flux_is_exactly_independent_of_its_true_height
        A D s p i J.1 J.2.2 h 0)
    rw [actualGraphVerticalFrozenJetTimeSource,q]
    exact congrArg (fun L : ℝ→L[ℝ]ℝ=>L 1)
      (hasFDerivAt_const (c:=actualGraphVerticalFrozenJetFlux (D.metricAt s p) i (J.1,0,J.2.2)) J.2.1).fderiv
  simp only [actualGraphVerticalOriginalLowerSource,t,zero_mul,Finset.sum_const_zero,sub_zero]

set_option maxHeartbeats 17000000 in
/-- On every genuine compact base chart the same registered ADM
height is a true full-jet weak solution, with the original
stationary volume density and zero lower time source. This is
the exact weak equation used by the ordinary word bootstrap. -/
theorem actualFilling_the_same_compact_ADM_physical_zero_pays_the_original_full_jet_weak_law
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (u : B→ℝ)
    (UC : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (P : D.pressureAdmissible s u)
    (Z : (D.registerSameHeight s u UC P).residual=0) (p : B) :
    let Ω : Opens SpaceModel := ⟨(A.chart p).target,(A.chart p).open_target⟩
    let G := D.metricAt s p
    let a := u∘(A.chart p).symm
    let J := actualGraphFullJetDisplay a
    ∃ O : Opens ActualGraphFullJet,MapsTo J Ω O∧
      (∀ i : Ix4,ContDiffOn ℝ ∞ (actualGraphVerticalFrozenJetFlux G i) O)∧
      (∀ Q : ActualGraphFullJet,actualGraphVerticalOriginalLowerSource G Q=0)∧
      ∀ φ : SpaceModel→ℝ,SmoothLocalTest Ω φ→
        (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphVerticalFrozenJetFlux G i.succ (J y))
          (actualGraphVerticalOriginalLowerSource G∘J) φ x)=0 := by
  intro Ω G a J
  let e := A.chart p
  let V : Set SpaceTimeModel := (fun z=>(actualAxisRepack z).2)⁻¹' (Ω : Set SpaceModel)
  let U := D.registerSameHeight s u UC P
  let READ := actualFillingNativeADMRead p
  have VC : ContDiff ℝ ∞ (fun z=>(actualAxisRepack z).2) :=
    contDiff_snd.comp actualAxisRepack.contDiff
  have Vo : IsOpen V := Ω.isOpen.preimage VC.continuous
  have st (z : SpaceTimeModel) : G z=G (READ (actualAxisRepack z).2) := by
    simp only [G,READ,actualFillingNativeADMRead,ActualFillingNativeADMAtlas.metricAt,
      ContinuousLinearEquiv.apply_symm_apply]
  have GS (i j : Ix4) : ContDiffOn ℝ ∞ (fun z=>G z i j) V := by
    have h : ContDiffOn ℝ ∞ (fun y=>G (READ y) i j) Ω := U.metricSmooth p i j
    have loc : MapsTo (fun z : SpaceTimeModel=>(actualAxisRepack z).2) V Ω := fun _ Z=>Z
    exact (h.comp VC.contDiffOn loc).congr
      (fun z _=>congrArg (fun b : Matrix Ix4 Ix4 ℝ=>b i j) (st z))
  have GN (z : SpaceTimeModel) (X : z∈V) : (G z).det<0 := by
    rw [st z]
    exact U.negative p _ (show (actualAxisRepack z).2∈(A.chart p).target from X)
  have slope (z : SpaceTimeModel) :
      actualGraphVerticalPhysicalSlope a z=actualFillingNativeGraphSlope A u p z := by
    funext i
    exact actualGraph_same_regraph_actual_slope_in_Appendix_axis a (actualAxisRepack z).2 i
  have pos (y : SpaceModel) (Y : y∈Ω) : 0<stationaryGraphPressure G
      (actualGraphVerticalPhysicalSlope a) (actualStationaryGraphWrittenInclusion a y) := by
    let x := actualStationaryGraphWrittenInclusion a y
    have coord : (actualAxisRepack x).2=y := by
      simp only [x,actualStationaryGraphWrittenInclusion,ContinuousLinearEquiv.apply_symm_apply]
    have g : G x=G (READ y) := by rw [st x,coord]
    have a' : actualGraphVerticalPhysicalSlope a x=actualFillingNativeGraphSlope A u p (READ y) := by
      rw [slope]
      funext i
      change chartDirectional (endUnitAxis i) a (actualAxisRepack x).2=
        chartDirectional (endUnitAxis i) a (actualAxisRepack (actualFillingNativeADMRead p y)).2
      rw [coord,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    change 0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope a) x
    unfold stationaryGraphPressure
    rw [g,a']
    exact P p y Y
  have each (y : Ω) : ∃ O : Opens ActualGraphFullJet,J y.val∈O∧
      ∀ i,ContDiffOn ℝ ∞ (actualGraphVerticalFrozenJetFlux G i) O := by
    have Y : actualStationaryGraphWrittenInclusion a y.val∈V := by
      change (actualAxisRepack (actualStationaryGraphWrittenInclusion a y.val)).2∈Ω
      simpa only [actualStationaryGraphWrittenInclusion,ContinuousLinearEquiv.apply_symm_apply] using y.property
    obtain ⟨O,Q,S,_⟩ := actualGraph_the_actual_tilted_height_pays_its_own_positive_jet_room_and_all_genuine_frozen_flux_derivatives
      G V Vo GS GN a y.val Y (pos y.val y.property)
    exact ⟨O,Q,S⟩
  choose O OJ FS using each
  let T : Opens ActualGraphFullJet := ⟨⋃ q : Ω,(O q : Set ActualGraphFullJet),
    isOpen_iUnion (fun q=>(O q).isOpen)⟩
  have into : MapsTo J Ω T := fun y Y=>mem_iUnion.mpr ⟨⟨y,Y⟩,OJ ⟨y,Y⟩⟩
  have ff (i : Ix4) : ContDiffOn ℝ ∞ (actualGraphVerticalFrozenJetFlux G i) T := by
    intro j Jt
    obtain ⟨q,Q⟩ := mem_iUnion.mp Jt
    exact ((FS q i).contDiffAt ((O q).isOpen.mem_nhds Q)).contDiffWithinAt
  have time (Q : ActualGraphFullJet) : actualGraphVerticalOriginalLowerSource G Q=0 :=
    actualFilling_native_ADM_original_lower_time_source_vanishes_on_the_same_full_jet A D s p Q
  let A₀ (i : Ix3) := actualGraphVerticalFrozenJetFlux G i.succ∘J
  let B₀ := actualNativeSpatialVolumeCurrent (A.metric p)
    (actualFillingRegisteredGraphCurrent A U.G U.read U.slope p)
  have flux (i : Ix3) (y : SpaceModel) (Y : y∈Ω) : B₀ y i=A₀ i y := by
    let F := actualFillingNativeGraphSlope A u p
    let ρ := actualHorizontalChartDensity (A.metric p) y
    have ρ₀ : ρ≠0 := (Real.sqrt_pos.mpr (A.metricPositive p y Y)).ne'
    have readF : A₀ i y=stationaryGraphSpatialFlux G F (READ y) i := by
      let k := (J y).2.2
      change actualGraphVerticalFrozenJetFlux G i.succ (y,a y,k)=_
      rw [actualFilling_native_ADM_frozen_flux_is_exactly_independent_of_its_true_height A D s p i.succ y k (a y) 0,
        ←actualGraph_frozen_jet_flux_same_true_regraph_slope G a i.succ y 0]
      change chartVolumeDensity G (READ y)*
        stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope a) (READ y) i.succ=_
      have eq : actualGraphVerticalPhysicalSlope a=F := funext slope
      simp only [eq,stationaryGraphSpatialFlux]
    change ρ*(stationaryGraphSpatialFlux G F (READ y) i/ρ)=A₀ i y
    rw [readF,mul_comm ρ,div_mul_cancel₀ _ ρ₀]
  have eqDiv (y : SpaceModel) (Y : y∈Ω) :
      (∑ i : Ix3,chartDirectional (endUnitAxis i) (A₀ i) y)=0 := by
    let x := e.symm y
    have X : x∈e.source := e.map_target Y
    have R := U.residual_reads_actual_written p x X
    have q : U.residual x=0 := congrFun Z x
    change U.residual x=actualSpatialCoordinateDivergence B₀ (e x)/
      actualHorizontalChartDensity (A.metric p) (e x) at R
    rw [q,e.right_inv Y] at R
    have d : actualSpatialCoordinateDivergence B₀ y=0 := by
      have ρ : actualHorizontalChartDensity (A.metric p) y≠0 :=
        (Real.sqrt_pos.mpr (A.metricPositive p y Y)).ne'
      simpa only [zero_mul] using (div_eq_iff ρ).mp R.symm
    rw [←d]
    unfold actualSpatialCoordinateDivergence
    apply Finset.sum_congr rfl
    intro i _
    have same : A₀ i=ᶠ[𝓝 y] (fun z=>B₀ z i) :=
      (Ω.isOpen.eventually_mem Y).mono fun z Z=>(flux i z Z).symm
    change (fderiv ℝ (A₀ i) y) (endUnitAxis i)=(fderiv ℝ (fun z=>B₀ z i) y) (endUnitAxis i)
    rw [same.fderiv_eq]
  have jC := actualGraph_true_jet_C1_of_original_C2 Ω a (UC p)
  have A₀C (i : Ix3) : ContDiffOn ℝ 1 (A₀ i) Ω :=
    ((ff i.succ).of_le (by simp)).comp jC into
  refine ⟨T,into,ff,time,?_⟩
  intro φ H
  have T0 : (actualGraphVerticalOriginalLowerSource G∘J)=(fun _ : SpaceModel=>0) :=
    funext (fun x=>time (J x))
  rw [T0]
  exact actualGraph_written_nonstationary_source_is_same_appendix_test Ω A₀ (fun _=>0)
    A₀C continuousOn_const eqDiv φ H.1 H.2.1 H.2.2

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualFilling_native_ADM_frozen_flux_is_exactly_independent_of_its_true_height
#print axioms EMClassification.Tod4.actualFilling_native_ADM_original_lower_time_source_vanishes_on_the_same_full_jet
#print axioms EMClassification.Tod4.actualFilling_the_same_compact_ADM_physical_zero_pays_the_original_full_jet_weak_law
