import C30RLead14BadSelection
import C30RLead14LocalRealWeakRoomR2
import C30RLead14OrbitBridgeR4

namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

/-- Centered affine tilted coordinates read the original spatial label
and the original stationary time, not a new flow. -/
def c30rLead14ReadTiltedRoom {Y : Type*} (v : SpaceModel)
    (base : SpaceModel → Y) (h : ℝ) (q : ℝ × SpaceModel) : Y × ℝ :=
  (base (actualGraphAffineTiltedOldSpatialRead v q),h+q.1)

/-- All local geometric data used at an actual moving graph cluster.
This type does not contain a limiting graph, convergence of any jet or
lapse, ellipticity as an independent input, or bound below for the
original lapse. The real finite approximating graphs, their weak
equation and exact physical re-read remain explicit. -/
structure C30RLead14PhysicalBadRoom {Y : Type*} [PseudoMetricSpace Y]
    (u L : ℕ → Y → ℝ) (i : ℕ → ℕ) (q : ℕ → Y) (x : Y) (h : ℝ) where
  sel : ℕ → ℕ
  selAtTop : Tendsto sel atTop atTop
  tilt : SpaceModel
  base : SpaceModel → Y
  baseCont : Continuous base
  baseOrigin : base 0 = x
  G : ℝ → Cov2
  U : Set (ℝ × SpaceTimeModel)
  Uo : IsOpen U
  Os : Opens ActualGraphParameterJet
  gSmooth : ∀ a b, ContDiffOn ℝ ∞ (fun z : ℝ × SpaceTimeModel => G z.1 z.2 a b) U
  gDet : ∀ z ∈ U, (G z.1 z.2).det < 0
  gSym : ∀ s z,(G s z).transpose = G s z
  gLorentz : ∀ z ∈ U,∃ F : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
    ∀ a b,actualFillingPair4 (G z.1 z.2) a b=graphMinkowskiPair (F a) (F b)
  eventRoom : MapsTo actualGraphNativeFullJetParameterEvent Os U
  pressure : ∀ z ∈ Os,0 < actualGraphNativeFullJetPressure (G z.1) z.2
  t : ℕ → ℝ
  s : ℝ
  tLim : Tendsto t atTop (𝓝 s)
  P : Set ℝ
  pCompact : IsCompact P
  tP : ∀ k,t k ∈ P
  sP : s ∈ P
  K : Set ActualGraphFullJet
  kCompact : IsCompact K
  kConvex : Convex ℝ K
  chamber : P ×ˢ K ⊆ Os
  V : SpaceTimeModel → SpaceTimeModel
  cone : ChartCone (G s) ((fun y => (s,y)) ⁻¹' U) V
  conn : ∀ y ∈ (fun y => (s,y)) ⁻¹' U, MetricConnectionAt (G s) y
  frameDim : Module.finrank ℝ SpaceTimeModel = 4
  nondegenerate : ∀ y ∈ (fun y => (s,y)) ⁻¹' U,
    ∀ v,(∀ a,chartB (G s) y a v = 0) → v = 0
  timeAxis : ∀ y ∈ (fun y => (s,y)) ⁻¹' U, chartB (G s) y (eAxis 0) (eAxis 0) < 0
  stationary : ∃ A : SpaceModel → Matrix Ix4 Ix4 ℝ,
    ∀ y ∈ (fun y => (s,y)) ⁻¹' U, G s y=A (actualGraphAffineTiltedOldSpatialRead tilt (actualAxisRepack y))
  R : ℝ
  radiiPos : 0 < R
  radiiLe : R ≤ 1
  d : ℝ
  d₁ : ℝ
  bigRoom : 3*R < d
  buffer : d < d₁
  B : ℝ
  ell : NNReal
  w : ℕ → SpaceModel → ℝ
  wC : ∀ k,ContDiffOn ℝ 1 (w k) (ball (0 : SpaceModel) d₁)
  wLip : ∀ k,LipschitzOnWith ell (w k) (ball (0 : SpaceModel) d₁)
  wBound : ∀ k y,y ∈ closedBall (0 : SpaceModel) d → |w k y| ≤ B
  wJet : ∀ k,MapsTo (actualGraphFullJetDisplay (w k)) (closedBall (0 : SpaceModel) d) K
  weak : ∀ k,∀ φ : SpaceModel→ℝ,ContDiff ℝ ∞ φ→tsupport φ⊆ball (0 : SpaceModel) d→
    (∫ y,stationaryGraphWeakIntegrand
      (fun y l=>actualGraphVerticalFrozenJetFlux (G (t k)) l.succ (actualGraphFullJetDisplay (w k) y))
      (actualGraphVerticalOriginalLowerSource (G (t k))∘actualGraphFullJetDisplay (w k)) φ y)=0
  same : ∀ᶠ k in atTop,∀ y ∈ ball (0 : SpaceModel) (R/4),
    let z := c30rLead14ReadTiltedRoom tilt base h (w k y,y)
    z.2=u (i (sel k)) z.1
  lapse : ∀ᶠ k in atTop,∀ y ∈ ball (0 : SpaceModel) (R/4),
    let z := c30rLead14ReadTiltedRoom tilt base h (w k y,y)
    L (i (sel k)) z.1=c30rLead14SignedLapseAtJointJet G (actualGraphAffineTiltedKillingColumn tilt)
      (t k,actualGraphFullJetDisplay (w k) y)
  moving : ℕ → SpaceModel
  movingLim : Tendsto moving atTop (𝓝 0)
  isBadRoot : ∀ᶠ k in atTop,(c30rLead14ReadTiltedRoom tilt base h (w k (moving k),moving k)).1=q (sel k)

set_option maxHeartbeats 0 in
/-- A true common regraph room for the clustered originals implies
strictly higher bad height on that very orbit. In particular, the
physical jet convergence used by the contradiction is **produced**
from their weak equation inside the room. -/
theorem c30rLead14_regraph_room_produces_higher_actual_bad_height
    {Y : Type*} [PseudoMetricSpace Y] (u L : ℕ → Y → ℝ) (ε : ℕ → ℝ)
    (e₀ : ∀ n,0 < ε n) (pos : ∀ n y,0 ≤ L n y)
    (i : ℕ → ℕ) (q : ℕ → Y) (iL : Tendsto i atTop atTop)
    (x : Y) (h : ℝ)
    (hL : Tendsto (fun k => u (i k) (q k)) atTop (𝓝 h))
    (lL : Tendsto (fun k => L (i k) (q k)) atTop (𝓝 0))
    (A : C30RLead14PhysicalBadRoom u L i q x h) :
    ∃ h' ∈ graphZeroLapseHeights u L ε x,h<h' := by
  let X := c30rLead14ReadTiltedRoom A.tilt A.base h
  let M : Set SpaceTimeModel := (fun y => (A.s,y)) ⁻¹' A.U
  let S := ball (0 : SpaceModel) (A.R/4)
  have Mo : IsOpen M := A.Uo.preimage (continuous_const.prodMk continuous_id)
  have MU : MapsTo (fun y => (A.s,y)) M A.U := fun _ e => e
  have cS : interior (closedBall (0 : SpaceModel) (A.R/4))=S :=
    interior_closedBall _ (div_ne_zero A.radiiPos.ne' (by norm_num))
  obtain ⟨r,w,rr,wC,wK,wlaw⟩ :=
    c30rLead14_local_lorentz_graphs_produce_their_own_smooth_moving_limit
      A.G A.U A.Os A.gSmooth A.gDet (fun z _ => A.gSym z.1 z.2) A.gLorentz
      A.eventRoom A.pressure (actualGraphAffineTiltedKillingColumn A.tilt)
      A.P A.pCompact A.t A.s A.tP A.sP A.tLim A.K A.kCompact A.kConvex A.chamber
      A.w A.ell 0 A.R A.d A.d₁ A.B A.radiiPos A.radiiLe A.bigRoom A.buffer
      A.wLip A.wC A.wBound A.wJet A.weak
  change ContDiffOn ℝ ∞ w (interior (closedBall (0 : SpaceModel) (A.R/4))) at wC
  rw [cS] at wC wK wlaw
  let j := i ∘ A.sel ∘ r
  let a := A.moving ∘ r
  have rL : Tendsto r atTop atTop := rr.tendsto_atTop
  have jr : Tendsto j atTop atTop := iL.comp (A.selAtTop.comp rL)
  have WO (y : SpaceModel) (Y : y ∈ S) : (A.s,actualGraphFullJetDisplay w y) ∈ A.Os :=
    A.chamber ⟨A.sP,wK Y⟩
  have WM : MapsTo (actualGraphTiltedRepackImmersion w) S M :=
    fun y Y => A.eventRoom (WO y Y)
  obtain ⟨B,Bstat⟩ := A.stationary
  have eqR : ∀ᶠ k in atTop,(X (A.w (r k) (a k),a k)).1=q (A.sel (r k)) :=
    rL.eventually A.isBadRoot
  have bh : Tendsto (fun k => u (j k) ((X (A.w (r k) (a k),a k)).1)) atTop (𝓝 h) :=
    ((hL.comp A.selAtTop).comp rL).congr' (eqR.mono (fun k e => congrArg (u (j k)) e.symm))
  have bl : Tendsto (fun k => L (j k) ((X (A.w (r k) (a k),a k)).1)) atTop (𝓝 0) :=
    ((lL.comp A.selAtTop).comp rL).congr' (eqR.mono (fun k e => congrArg (L (j k)) e.symm))
  have final := c30rLead14_same_native_tilted_jet_moves_the_bad_height_up u L ε e₀ j jr r rL
    A.G A.U A.Os A.gSmooth A.gDet A.eventRoom A.pressure A.s A.t A.tLim
    A.tilt A.V M Mo MU A.cone (A.gSym A.s) A.conn A.frameDim A.nondegenerate B Bstat A.timeAxis
    (A.R/4) (div_pos A.radiiPos (by norm_num)) w A.w wC WM WO
    (fun y Y => (wlaw y Y).1) (fun y Y a AL => ((wlaw y Y).2 a AL).1)
    A.base A.baseCont h pos (rL.eventually A.same) (rL.eventually A.lapse)
    ⟨a,A.movingLim.comp rL,bh,bl⟩
  rwa [A.baseOrigin] at final

set_option maxHeartbeats 0 in
/-- On any true compact part covered by genuine regraphs at every moving
bad event, the same original lapse is bounded below for the late graphs.
This is the zero-lapse exclusion of the manuscript, with its analytic
and geometric requirements stated separately from existence of fillings. -/
theorem c30rLead14_uniform_actual_lapse_from_local_physical_regraphs
    {Y : Type*} [PseudoMetricSpace Y]
    (u L : ℕ → Y → ℝ) (ε : ℕ→ℝ) (en : Antitone ε) (e₀ : ∀ k,0<ε k)
    (eL : Tendsto ε atTop (𝓝 0)) (pos : ∀ k y,0 ≤ L k y)
    (K : Set Y) (Kc : IsCompact K) (N : ℕ) (a b : ℝ)
    (height : ∀ x ∈ K, ∀ᶠ y in 𝓝 x,∀ n≥N,u n y∈Icc a b)
    (room : ∀ x∈K,∀ (h : ℝ) (i : ℕ→ℕ) (q : ℕ→Y),Tendsto i atTop atTop →
      Tendsto (fun k => (q k,u (i k) (q k))) atTop (𝓝 (x,h)) →
      Tendsto (fun k => L (i k) (q k)) atTop (𝓝 0) →
      Nonempty (C30RLead14PhysicalBadRoom u L i q x h)) :
    ∃ k≥N,0<ε k ∧ ∀ n≥k,∀ x∈K,ε k<L n x := by
  apply actualGraph_native_graphcompact_uniform_lapse_from_neighbor_height_and_higher_own_orbits
    u L ε en e₀ K Kc N a b height
  intro x X h H
  obtain ⟨i,q,_,iL,hq,lq⟩ := c30rLead14_zero_cluster_selects_original_spacetime_points u L ε e₀ eL pos x h H
  obtain ⟨W⟩ := room x X h i q iL hq lq
  have hL : Tendsto (fun k=>u (i k) (q k)) atTop (𝓝 h) := continuous_snd.continuousAt.tendsto.comp hq
  exact c30rLead14_regraph_room_produces_higher_actual_bad_height u L ε e₀ pos i q iL x h hL lq W

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_regraph_room_produces_higher_actual_bad_height
#print axioms EMClassification.Tod4.c30rLead14_uniform_actual_lapse_from_local_physical_regraphs
