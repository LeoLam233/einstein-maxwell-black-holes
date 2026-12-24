import C30RTod5ActualFiniteSourceGraphsProduceTheMovingBadLapseRoomR5

namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

/-- Recenter the genuine tilted room and absorb its preliminary tail
into its recorded selection. In particular the original bad heights
are still tested with the original physical labels and the original
lapse sequence, not the lapse of the tilted vertical. -/
def C30RLead14PhysicalBadRoom.relabel_actual_same_stationary_events
    {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {u L : ℕ→Y→ℝ} {i : ℕ→ℕ} {q : ℕ→Y} {x : Y} {h : ℝ}
    {k : ℕ→ℕ} (kL : Tendsto k atTop atTop)
    (f : Z→Y) (fc : Continuous f) {x₀ : Z} (base : f x₀=x)
    {q₀ : ℕ→Z} (qread : ∀ᶠ n in atTop,f (q₀ n)=q (k n))
    (A : C30RLead14PhysicalBadRoom
      (fun n y=>u n (f y)) (fun n y=>L n (f y)) (i∘k) q₀ x₀ h) :
    C30RLead14PhysicalBadRoom u L i q x h where
  sel := k∘A.sel
  selAtTop := kL.comp A.selAtTop
  tilt := A.tilt
  base := f∘A.base
  baseCont := fc.comp A.baseCont
  baseOrigin := (congrArg f A.baseOrigin).trans base
  G := A.G
  U := A.U
  Uo := A.Uo
  Os := A.Os
  gSmooth := A.gSmooth
  gDet := A.gDet
  gSym := A.gSym
  gLorentz := A.gLorentz
  eventRoom := A.eventRoom
  pressure := A.pressure
  t := A.t
  s := A.s
  tLim := A.tLim
  P := A.P
  pCompact := A.pCompact
  tP := A.tP
  sP := A.sP
  K := A.K
  kCompact := A.kCompact
  kConvex := A.kConvex
  chamber := A.chamber
  V := A.V
  cone := A.cone
  conn := A.conn
  frameDim := A.frameDim
  nondegenerate := A.nondegenerate
  timeAxis := A.timeAxis
  stationary := A.stationary
  R := A.R
  radiiPos := A.radiiPos
  radiiLe := A.radiiLe
  d := A.d
  d₁ := A.d₁
  bigRoom := A.bigRoom
  buffer := A.buffer
  B := A.B
  ell := A.ell
  w := A.w
  wC := A.wC
  wLip := A.wLip
  wBound := A.wBound
  wJet := A.wJet
  weak := A.weak
  same := by
    filter_upwards [A.same] with k H
    intro y Y
    exact H y Y
  lapse := by
    filter_upwards [A.lapse] with k H
    intro y Y
    exact H y Y
  moving := A.moving
  movingLim := A.movingLim
  isBadRoot := by
    filter_upwards [A.isBadRoot,A.selAtTop.eventually qread] with n U Q
    exact (congrArg f U).trans Q

attribute [local irreducible] chartB stationaryGraphNormalCoord
  actualGraphImmersionMaximalGauge

/-- Uniform lower stationary lapse on a fixed retained compact
piece, proved from the actual smooth finite source graphs in any
of their own affine recenterings. A stationary coordinate slope,
a stationary lapse lower bound on the approximants, and a chosen
limiting graph are not premises. The angles entering the local
room producer are true unit-normal bounds in the physical chart
and come from the fixed comparison-clock estimate. -/
theorem c30rTod5_the_true_finite_recentered_graphs_discharge_the_bad_height_argument_on_the_entire_compact_piece
    (u L : ℕ→SpaceModel→ℝ) (ε : ℕ→ℝ) (en : Antitone ε)
    (εp : ∀ k,0<ε k) (εL : Tendsto ε atTop (𝓝 0)) (pos : ∀ k y,0≤L k y)
    (K : Set SpaceModel) (Kc : IsCompact K) (N : ℕ) (a b : ℝ)
    (height : ∀ x∈K,∀ᶠ y in 𝓝 x,∀ n≥N,u n y∈Icc a b)
    (producer : ∀ x∈K,∀ (h : ℝ) (i : ℕ→ℕ) (q : ℕ→SpaceModel),Tendsto i atTop atTop →
      Tendsto (fun k=>(q k,u (i k) (q k))) atTop (𝓝 (x,h)) →
      Tendsto (fun k=>L (i k) (q k)) atTop (𝓝 0) →
      ∃ (G : ℝ→Cov2) (U : Set (ℝ×SpaceTimeModel)) (O : Set SpaceModel)
        (t : ℕ→ℝ) (s : ℝ) (v : SpaceModel) (A M δ : ℝ),
        IsOpen U ∧ IsOpen O ∧ (0:SpaceModel)∈O ∧
        A≥0 ∧ M≥0 ∧ 0<δ ∧
        (∀ a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 a b) U) ∧
        (∀ z∈U,(G z.1 z.2).det<0) ∧ (∀ s z,(G s z).transpose=G s z) ∧
        (∀ z∈U,∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
          ∀ a b,chartB (G z.1) z.2 a b=graphMinkowskiPair (J a) (J b)) ∧
        Tendsto t atTop (𝓝 s) ∧ (s,0)∈U ∧
        (∀ z∈U,chartB (G z.1) z.2 (actualAxisRepack.symm (1,v))
          (actualAxisRepack.symm (1,v))<0) ∧
        (∃ B : SpaceModel→Matrix Ix4 Ix4 ℝ,
          ∀ z∈(fun z=>(s,z)) ⁻¹' U,G s z=B (actualAxisRepack z).2) ∧
        ∀ᶠ n in atTop,∀ y∈O,
          let w := fun z=>u (i n) (x+z)-h
          let p := actualGraphTiltedRepackImmersion w y
          let sl := actualGraphVerticalPhysicalSlope w
          let ν := stationaryGraphNormalCoord (G (t n)) sl
          ContDiffAt ℝ ∞ w y ∧
          C30RLead14OneActualOldGraphNormalPrice (G (t n)) w v y A M δ ∧
          (t n,p)∈U ∧
          actualGraphImmersionMaximalGauge (G (t n)) (actualGraphTiltedRepackImmersion w)
            (ν∘actualGraphTiltedRepackImmersion w) y=0 ∧
          L (i n) (x+y)=-chartB (G (t n)) p (ν p) (eAxis 0)) :
    ∃ k≥N,0<ε k ∧ ∀ n≥k,∀ x∈K,ε k<L n x := by
  apply c30rLead14_uniform_actual_lapse_from_local_physical_regraphs
    u L ε en εp εL pos K Kc N a b height
  intro x X h i q iL qL lL
  obtain ⟨G,U,O,t,s,v,A,M,δ,Uo,Oo,O0,A0,M0,δ0,gS,gD,gSym,gLor,tL,zU,time,stationary,finite⟩ :=
    producer x X h i q iL qL lL
  let u₀ : ℕ→SpaceModel→ℝ := fun n y=>u n (x+y)
  let L₀ : ℕ→SpaceModel→ℝ := fun n y=>L n (x+y)
  let q₀ : ℕ→SpaceModel := fun n=>q n-x
  have eq (n : ℕ) : x+q₀ n=q n := by dsimp only [q₀]; abel
  have q0 : Tendsto q₀ atTop (𝓝 (0:SpaceModel)) := by
    have C : Tendsto q atTop (𝓝 x) := continuous_fst.continuousAt.tendsto.comp qL
    simpa only [sub_self] using C.sub (tendsto_const_nhds (x:=x))
  have ht : Tendsto (fun n=>u (i n) (q n)) atTop (𝓝 h) :=
    continuous_snd.continuousAt.tendsto.comp qL
  have h₀ : Tendsto (fun n=>u₀ (i n) (q₀ n)) atTop (𝓝 h) :=
    ht.congr' (Eventually.of_forall (fun n=>(congrArg (u (i n)) (eq n)).symm))
  obtain ⟨sel,selL,⟨W⟩⟩ :=
    c30rTod5_the_actual_finite_original_graphs_produce_their_own_tilted_bad_lapse_room
      u₀ L₀ i q₀ h q0 h₀ G U Uo gS gD gSym gLor t s tL zU v time stationary O Oo O0 A M δ A0 M0 δ0 finite
  let f : SpaceModel→SpaceModel := fun y=>x+y
  have ff : Continuous f := continuous_const.add continuous_id
  have qRead : ∀ᶠ n in atTop,f (q₀ (sel n))=q (sel n) := Eventually.of_forall <| fun n=>eq (sel n)
  have fixedRoom : C30RLead14PhysicalBadRoom u L i q x h :=
    W.relabel_actual_same_stationary_events selL f ff (add_zero x) qRead
  exact ⟨fixedRoom⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RLead14PhysicalBadRoom.relabel_actual_same_stationary_events
#print axioms EMClassification.Tod4.c30rTod5_the_true_finite_recentered_graphs_discharge_the_bad_height_argument_on_the_entire_compact_piece
