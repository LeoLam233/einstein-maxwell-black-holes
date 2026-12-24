import C30RTod5TrueUnchangedRoomReceivesEachFilledWeakGraphR6
import C30RTod5GermLocalMetricConnectionR2
import C30RLead14AffinePreservesTrueGraphR3
import TOD4_TOD5_GRAPH_ACTUAL_EACH_TRUE_TILTED_HEIGHT_HAS_ITS_OWN_OPEN_POSITIVE_JET_FOR_THE_FULL_PHYSICAL_FLUX_R6
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_SMOOTH_TILTED_FLUX_AND_TIME_SOURCE_RECOVER_THEIR_ORIGINAL_POINTWISE_LAW_R2
import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_LIMIT_MAXIMAL_GAUGE_NEEDS_PRESSURE_ONLY_ON_ITS_OWN_PHYSICAL_GRAPH_R2

namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section

/-- Each actual finite filled solution is already a classical maximal
immersion in the part where its metric is the genuine original sharp
tensor. This picks the timelike observer from the actual local
Lorentz room. The original stationary time need not be temporal for
the sharp family, and the stationary Killing direction may be
spacelike there. Every fact is about the same height and the same
normal, not a second solution or an assumed tilted equation. -/
theorem c30rTod5_the_true_finite_filled_graph_has_its_own_original_sharp_maximal_gauge_with_a_real_local_observer
    {B : Type*} [TopologicalSpace B] [T2Space B]
    [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (p : B) (u : B→ᵇℝ)
    (UC : ∀ q,ContDiffOn ℝ ∞ (u∘(A.chart q).symm) (A.chart q).target)
    (P : D.pressureAdmissible s u) (Z : actualFillingCompactADMPhysicalResidual A D s u=0)
    (G : Cov2) (w : SpaceModel→ℝ)
    (O : Set SpaceModel) (Oo : IsOpen O) (inO : O⊆(A.chart p).target)
    (readH : EqOn w (u∘(A.chart p).symm) O)
    (readG : ∀ t y,y∈O→G (actualAxisRepack.symm (t,y))=D.metricAt s p (actualAxisRepack.symm (t,y)))
    (V : Set SpaceTimeModel) (Vo : IsOpen V)
    (gs : ∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) V)
    (gd : ∀ z∈V,(G z).det<0) (gsym : ∀ z∈V,(G z).transpose=G z)
    (gl : ∀ z∈V,∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,chartB G z a b=graphMinkowskiPair (L a) (L b))
    (obs : SpaceTimeModel→SpaceTimeModel) (osc : ContinuousOn obs V)
    (ost : ∀ z∈V,chartB G z (obs z) (obs z)<0)
    (cover : MapsTo (actualStationaryGraphWrittenInclusion w) O V) :
    let j := actualStationaryGraphWrittenInclusion w
    let ν := stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope w)
    ContDiffOn ℝ ∞ w O ∧
    (∃ U : Set SpaceTimeModel,IsOpen U ∧ MapsTo j O U ∧ ContDiffOn ℝ ∞ ν U) ∧
    ∀ y∈O,0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) (j y) ∧
      chartB G (j y) (ν (j y)) (ν (j y))=(-1:ℝ) ∧
      (∀ v,chartB G (j y) (ν (j y)) (fderiv ℝ j y v)=0) ∧
      (∀ v : SpaceModel,v≠0→0<endMatrixPair (actualGraphImmersionNativeH G j y) v v) ∧
      actualGraphImmersionMaximalGauge G j (ν∘j) y=0 := by
  classical
  intro j ν
  let W : Opens SpaceModel := ⟨O,Oo⟩
  let J := actualGraphFullJetDisplay w
  let F (i : Ix3) := actualGraphVerticalFrozenJetFlux G i.succ
  let l := actualGraphVerticalOriginalLowerSource G
  have C2 (q : B) : ContDiffOn ℝ 2 (u∘(A.chart q).symm) (A.chart q).target := (UC q).of_le (by simp)
  obtain ⟨price,equation⟩ :=
    c30rTod5_the_unchanged_original_room_receives_the_true_weak_Maximal_equation_from_each_filling
      A D s p u C2 P Z O Oo inO G w readH readG
  have ws : ContDiffOn ℝ ∞ w O := ((UC p).mono inO).congr readH
  have P' (y : SpaceModel) (Y : y∈O) :
      0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w) (j y) := by
    change 0<stationaryGraphPressure G (actualGraphVerticalPhysicalSlope w)
      (actualGraphTiltedRepackImmersion w y)
    rw [c30rLead14_true_tilted_pressure_is_the_actual_full_jet_read]
    exact price y Y
  have gives (y : W) : ∃ U : Opens ActualGraphFullJet,
      J y.val∈U ∧ (∀ i,ContDiffOn ℝ ∞ (F i) U) ∧ ContDiffOn ℝ ∞ l U := by
    obtain ⟨U,hit,reg,lo⟩ :=
      actualGraph_the_actual_tilted_height_pays_its_own_positive_jet_room_and_all_genuine_frozen_flux_derivatives
        G V Vo gs gd w y.val (cover y.property) (P' y.val y.property)
    exact ⟨U,hit,fun i=>reg i.succ,lo⟩
  choose U jl fs ls using gives
  let U₀ : Set ActualGraphFullJet := ⋃ y : W,(U y : Set ActualGraphFullJet)
  have Uo : IsOpen U₀ := isOpen_iUnion fun y : W=>(U y).isOpen
  have Jan : MapsTo J W U₀ := fun y Y=>mem_iUnion.mpr ⟨⟨y,Y⟩,jl ⟨y,Y⟩⟩
  have fS (i : Ix3) : ContDiffOn ℝ 1 (F i) U₀ := by
    intro z Z
    obtain ⟨q,Q⟩ := mem_iUnion.mp Z
    exact (((fs q i).contDiffAt ((U q).isOpen.mem_nhds Q)).of_le (by simp)).contDiffWithinAt
  have lS : ContinuousOn l U₀ := by
    intro z Z
    obtain ⟨q,Q⟩ := mem_iUnion.mp Z
    exact ((ls q).contDiffAt ((U q).isOpen.mem_nhds Q)).continuousAt.continuousWithinAt
  have WE (φ : SpaceModel→ℝ) (test : SmoothLocalTest W φ) :
      (∫ y,stationaryGraphWeakIntegrand (fun q i=>F i (J q)) (fun q=>l (J q)) φ y)=0 :=
    equation φ test.1 test.2.1 test.2.2
  have strong := actualGraph_true_C2_tilted_weak_limit_pays_the_same_classical_nonstationary_full_jet_equation
    W U₀ Uo w (ws.of_le (by simp)) F l fS lS Jan WE
  obtain ⟨cone,conn⟩ :=
    c30rTod5_the_real_native_open_physical_lorentz_chart_has_its_own_local_geodesic_cone
      G V Vo gs (fun z Z=>(gd z Z).ne) gsym gl obs osc ost
  obtain ⟨extended,normal⟩ :=
    actualGraph_the_smooth_original_limit_with_its_own_physical_jet_equation_pays_an_ambient_normal_and_true_maximal_gauge
      G w O V Oo Vo ws gs gsym gd conn cover obs cone P' strong
  exact ⟨ws,extended,fun y Y=>⟨P' y Y,normal y Y⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_true_finite_filled_graph_has_its_own_original_sharp_maximal_gauge_with_a_real_local_observer
