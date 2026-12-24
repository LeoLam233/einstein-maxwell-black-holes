import C30RTod5SameOldRoomFromRealHeightsR3
import C30RTod5OneActualOriginalRoomReceivesCofinalMaximalGraphLimitR3
import C30RTod5OneCofinalOriginalHeightCarriesAllNativeMaximalGermsR3

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric TopologicalSpace
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.StationaryTransform
open Tod3.SpinClifford Tod3.SpinWeak
open scoped Manifold Topology ContDiff BoundedContinuousFunction
noncomputable section

/-- An original compact convex jet chamber remains the SAME chamber
after restricting its graph and test domains into a prescribed native
chart buffer. No second limit, metric, or new jet chamber is selected. -/
theorem C30RTod5OldJetRoom.restrict_to_the_prescribed_true_original_chart_buffer
    {G : ℝ→Cov2} {U : Set (ℝ×SpaceTimeModel)} {s : ℝ} {t : ℕ→ℝ}
    {w : ℕ→SpaceModel→ℝ} {x : SpaceModel}
    (A : C30RTod5OldJetRoom G U s t w x) (ρ : ℝ) (ρ0 : 0<ρ) :
    ∃ B : C30RTod5OldJetRoom G U s t w x,B.d₁<ρ := by
  have dA : 0<A.d := by linarith only [A.room,A.rpos]
  let d := min (A.d/2) (min (ρ/4) 1)
  let R := d/4
  let d₁ := 2*d
  have d0 : 0<d := lt_min (half_pos dA) (lt_min (by positivity) zero_lt_one)
  have dA' : d≤A.d := (min_le_left _ _).trans (half_le_self dA.le)
  have dρ : d≤ρ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have dd : d≤1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨{
    O := A.O, P := A.P, K := A.K, pcompact := A.pcompact, pins := A.pins,
    kcompact := A.kcompact, kconvex := A.kconvex, event := A.event, pressure := A.pressure,
    chamber := A.chamber, R := R, d := d, d₁ := d₁, b := A.b,
    rpos := by dsimp only [R]; positivity
    small := by dsimp only [R]; linarith only [dd]
    room := by dsimp only [R]; linarith only [d0]
    buffer := by dsimp only [d₁]; linarith only [d0]
    eventuallyInside := A.eventuallyInside.mono (fun n N=>⟨N.1,
      fun y Y=>N.2.1 y (closedBall_subset_closedBall dA' Y),
      fun y Y=>N.2.2 (closedBall_subset_closedBall dA' Y)⟩) },?_⟩
  dsimp only [d₁]
  linarith only [dρ,ρ0]

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- The same returned physical room retains a true first-jet sequence
at its own center, in addition to the height readback on its open
patch. It is sufficient for the physical contact inequality; no
second derivative convergence is needed to pass that inequality. -/
structure C30RTod5CofinalOriginalFirstJetRoom
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (s : ℝ) (u : ℕ→C30RBase H→ℝ) (d : ℕ→ℕ) (p : C30RBase H) where
  native : C30RTod5CofinalReturnedNativeRoom D Q s u d p
  select : ℕ→ℕ
  selectMono : StrictMono select
  centerJet : Tendsto
    (fun n=>actualGraphFullJetDisplay (c30rNativeHeight H (u (d (select n))) p) (c30rModelCenter H p))
    atTop (𝓝 (actualGraphFullJetDisplay native.w (c30rModelCenter H p)))

attribute [local irreducible] chartB c30rGSharpFromOriginal c30rNativeHeight
  actualFillingCompactADMPhysicalResidual

set_option maxHeartbeats 1200000 in
/-- Actual cofinal finite solutions, a fixed original chart and its
real graph pressure and slope price produce the genuine local
maximal limit used by the original diagonal. The necessary compact
convex full-jet room is obtained in the chart, the originals are
kept on their respective varying fills, and the chosen subsequence
recovers the values of that very same global original height. -/
theorem c30rTod5_a_real_cofinal_sequence_and_its_native_pressure_price_produce_its_actual_returned_maximal_room
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H) (p : C30RBase H)
    (Y : ℕ→Type*) [Ytop : ∀ n,TopologicalSpace (Y n)] [Ysep : ∀ n,T2Space (Y n)]
    [Ychart : ∀ n,ChartedSpace SpaceModel (Y n)] [Ysmooth : ∀ n,IsManifold CutModel ∞ (Y n)]
    (A : ∀ n,ActualSpatialMetricAtlas (Y n)) (F : ∀ n,ActualFillingNativeADMAtlas (A n))
    (t : ℕ→ℝ) (s : ℝ) (ss : s∈Icc (0:ℝ) 1) (tL : Tendsto t atTop (𝓝 s))
    (h : ∀ n,Y n→ᵇℝ) (u : ℕ→C30RBase H→ℝ) (d : ℕ→ℕ) (dm : StrictMono d)
    (smoothFill : ∀ n q,ContDiffOn ℝ 2 (h n∘((A n).chart q).symm) ((A n).chart q).target)
    (pFill : ∀ n,(F n).pressureAdmissible (t n) (h n))
    (zFill : ∀ n,actualFillingCompactADMPhysicalResidual (A n) (F n) (t n) (h n)=0) :
    letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
    let x := c30rModelCenter H p
    let w := fun n=>c30rNativeHeight H (u (d n)) p
    let G := fun t=>c30rGSharpFromOriginal D Q p t
    ∀ (U : Set (ℝ×SpaceTimeModel)),IsOpen U→
      (∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) U) →
      (∀ z∈U,(G z.1 z.2).det<0) →
      (∀ z∈U,(G z.1 z.2).transpose=G z.1 z.2) →
      (∀ z∈U,∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ a b,actualFillingPair4 (G z.1 z.2) a b=graphMinkowskiPair (J a) (J b)) →
      ∀ (a : ℝ), (s,actualAxisRepack.symm (a,x))∈U →
      Tendsto (fun n=>w n x) atTop (𝓝 a) →
      ∀ (W : SpaceTimeModel) (J : SpaceTimeModel≃L[ℝ]SpaceTimeModel),
        (∀ b c,actualFillingPair4 (G s (actualAxisRepack.symm (a,x))) b c=graphMinkowskiPair (J b) (J c)) →
        chartB (G s) (actualAxisRepack.symm (a,x)) W W<0 → 0<J W 0 →
      ∀ (ρ m M : ℝ) (ell : NNReal),0<ρ→0<m→
        ball x ρ⊆(extChartAt CutModel p).target →
        (s=1 ∨ ∀ y∈ball x ρ,∀ v : SpaceModel→ℝ,c30rOriginalF H (c30rLocalGraphInSpacetime D p v y)<1) →
        (∀ᶠ n in atTop,LipschitzOnWith ell (w n) (ball x ρ) ∧
          ∀ y∈ball x ρ,
            let P := (actualGraphFullJetDisplay (w n) y).2.2
            P∈closedBall (0:SpaceModel) M ∧
            m≤actualGraphJointParameterPressure G (t (d n),y,w n y,P) ∧
            0<((fun i=>c30rLead14OriginalConormal P i) ⬝ᵥ (fun i=>W i))) →
        (∀ᶠ n in atTop,∃ P : Y (d n),ball x ρ⊆((A (d n)).chart P).target ∧
          EqOn (w n) (h (d n)∘((A (d n)).chart P).symm) (ball x ρ) ∧
          ∀ a y,y∈ball x ρ→G (t (d n)) (actualAxisRepack.symm (a,y))=
            (F (d n)).metricAt (t (d n)) P (actualAxisRepack.symm (a,y))) →
        Nonempty (C30RTod5CofinalOriginalFirstJetRoom D Q s u d p) := by
  letI : ChartedSpace SpaceModel (C30RBase H) := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ (C30RBase H) := H.actualOrbitIsManifold
  intro x w G U Uo gS gD gSym gLor a Z aL W J FJ TW FW ρ m M ell ρ0 m0 target regular price reads
  obtain ⟨C⟩ := c30rTod5_same_old_heights_and_true_normal_price_enter_one_compact_physical_R11_room
    G U Uo gS gD s a x Z (gSym _ Z) J FJ W TW FW (t∘d) w
    (tL.comp dm.tendsto_atTop) aL ρ m M ρ0 m0 ell price
  obtain ⟨B,inside⟩ := C.restrict_to_the_prescribed_true_original_chart_buffer ρ ρ0
  obtain ⟨N,later⟩ := eventually_atTop.mp ((B.eventuallyInside.and price).and reads)
  let j := fun n : ℕ=>N+n
  have jm : StrictMono j := fun a b ab=>Nat.add_lt_add_left ab N
  let k := d∘j
  have km : StrictMono k := dm.comp jm
  have reach (n : ℕ) := later (j n) (Nat.le_add_right _ _)
  choose Q₀ Qchart Qheight Qmetric using (fun n=>(reach n).2)
  let Y₀ := fun n=>Y (k n)
  letI top₀ : ∀ n,TopologicalSpace (Y₀ n) := fun n=>Ytop (k n)
  letI sep₀ : ∀ n,T2Space (Y₀ n) := fun n=>Ysep (k n)
  letI chart₀ : ∀ n,ChartedSpace SpaceModel (Y₀ n) := fun n=>Ychart (k n)
  letI mani₀ : ∀ n,IsManifold CutModel ∞ (Y₀ n) := fun n=>Ysmooth (k n)
  let d₁ := B.d₁
  have room : ball x d₁⊆ball x ρ := ball_subset_ball inside.le
  have src (y : SpaceModel) (Y' : y∈ball x d₁) :
      c30rInsideSource H p (actualAxisRepack.symm (0,y)) := by
    change (actualAxisRepack (actualAxisRepack.symm (0,y))).2∈(extChartAt CutModel p).target
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact target (room Y')
  have reg : s=1 ∨ ∀ y∈ball x d₁,∀ v : SpaceModel→ℝ,
      c30rOriginalF H (c30rLocalGraphInSpacetime D p v y)<1 :=
    regular.imp id (fun f y Y' v=>f y (room Y') v)
  let A₀ (n : ℕ) : ActualSpatialMetricAtlas (Y₀ n) := A (k n)
  let F₀ (n : ℕ) : ActualFillingNativeADMAtlas (A₀ n) := F (k n)
  let h₀ (n : ℕ) : Y₀ n→ᵇℝ := h (k n)
  let τ₀ : ℕ→ℝ := t∘k
  let w₀ : ℕ→SpaceModel→ℝ := w∘j
  have τL : Tendsto τ₀ atTop (𝓝 s) := tL.comp km.tendsto_atTop
  have tP (n : ℕ) : τ₀ n∈B.P := (reach n).1.1.1
  have lip (n : ℕ) : LipschitzOnWith ell (w₀ n) (ball x d₁) := (reach n).1.2.1.mono room
  have hbd (n : ℕ) (y : SpaceModel) (Y' : y∈closedBall x B.d) : |w₀ n y|≤B.b :=
    (reach n).1.1.2.1 y Y'
  have jets (n : ℕ) : MapsTo (actualGraphFullJetDisplay (w₀ n)) (closedBall x B.d) B.K :=
    (reach n).1.1.2.2
  have activeChart (n : ℕ) : ball x d₁⊆((A₀ n).chart (Q₀ n)).target := room.trans (Qchart n)
  have readHeight (n : ℕ) : EqOn (w₀ n) (h₀ n∘((A₀ n).chart (Q₀ n)).symm) (ball x d₁) :=
    (Qheight n).mono room
  have readMetric (n : ℕ) (a : ℝ) (y : SpaceModel) (Y' : y∈ball x d₁) :
      G (τ₀ n) (actualAxisRepack.symm (a,y))=
        (F₀ n).metricAt (τ₀ n) (Q₀ n) (actualAxisRepack.symm (a,y)) := Qmetric n a y (room Y')
  have smooth₀ (n : ℕ) (q : Y₀ n) :
      ContDiffOn ℝ 2 (h₀ n∘((A₀ n).chart q).symm) ((A₀ n).chart q).target :=
    smoothFill (k n) q
  have P₀ (n : ℕ) : (F₀ n).pressureAdmissible (τ₀ n) (h₀ n) := pFill (k n)
  have Z₀ (n : ℕ) : actualFillingCompactADMPhysicalResidual (A₀ n) (F₀ n) (τ₀ n) (h₀ n)=0 := zFill (k n)
  obtain ⟨r,f,rm,fc,law⟩ :=
    c30rTod5_the_cofinal_true_filled_solutions_generate_a_smooth_limit_with_its_genuine_original_normal_divergence
      D Q p Y₀ A₀ F₀ Q₀ τ₀ s ss τL h₀ w₀ smooth₀ P₀ Z₀ U Uo B.O B.P B.pcompact tP B.pins
      B.K B.kcompact B.kconvex B.chamber (eAxis 0) ell x B.R B.d d₁ B.b B.rpos B.small B.room B.buffer
      lip hbd jets src activeChart readHeight readMetric gS gD gSym gLor B.event B.pressure reg
  let V := interior (closedBall x (B.R/4))
  have xpos : 0<B.R/4 := by linarith only [B.rpos]
  have xc : x∈V := by
    unfold V
    rw [interior_closedBall _ xpos.ne']
    exact mem_ball_self xpos
  have Vt : V⊆(extChartAt CutModel p).target := interior_subset.trans
    ((closedBall_subset_ball (by linarith only [B.rpos,B.room,B.buffer])).trans (room.trans target))
  let body : C30RTod5CofinalReturnedNativeRoom D Q s u d p :=
    { V := V, openV := isOpen_interior, point := xc, inside := Vt, w := f, smooth := fc
      equation := ⟨(law x xc).1,(law x xc).2.1⟩, read := by
        intro y Y'
        refine ⟨j∘r,fun _=>(extChartAt CutModel p).symm y,jm.tendsto_atTop.comp rm.tendsto_atTop,
          tendsto_const_nhds,?_⟩
        have jets := ((law y Y').2.2 (fun _=>y) tendsto_const_nhds).1
        let readHeight : ActualGraphFullJet→ℝ := fun q=>q.2.1
        have Rc : Continuous readHeight := continuous_fst.comp continuous_snd
        have J : Tendsto (fun n=>w₀ (r n) y) atTop (𝓝 (f y)) :=
          Rc.continuousAt.tendsto.comp jets
        have heightRead : (fun n=>w₀ (r n) y)=
            (fun n=>u (d (j (r n))) ((extChartAt CutModel p).symm y)) := by
          funext n
          change c30rNativeHeight H (u (d (j (r n)))) p y=_
          simp only [c30rNativeHeight,Function.comp_apply]
        rwa [heightRead] at J }
  have jet := ((law x xc).2.2 (fun _=>x) tendsto_const_nhds).1
  exact ⟨⟨body,j∘r,jm.comp rm,jet⟩⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.C30RTod5OldJetRoom.restrict_to_the_prescribed_true_original_chart_buffer
#print axioms EMClassification.Tod4.c30rTod5_a_real_cofinal_sequence_and_its_native_pressure_price_produce_its_actual_returned_maximal_room
