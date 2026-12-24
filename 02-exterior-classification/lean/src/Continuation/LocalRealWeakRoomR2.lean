import C30RLead14LorentzRoom

namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace
open Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

private theorem c30rLead14_local_height_equality_preserves_the_native_jet
    {u v : SpaceModel → ℝ} {x : SpaceModel} (h : u =ᶠ[𝓝 x] v) :
    actualGraphFullJetDisplay u x = actualGraphFullJetDisplay v x := by
  unfold actualGraphFullJetDisplay
  rw [h.eq_of_nhds, h.fderiv_eq]

set_option maxHeartbeats 0 in
/-- Real-valued heights may be extended as Lipschitz functions for the
compactness argument. Their physical signed lapse, their variational law
and their entire moving jets are unchanged on the original tilted room.
The ambient extension permits no artificial geometric hypothesis outside
the ball; the original first variation has a strictly interior test. -/
theorem c30rLead14_local_lorentz_graphs_produce_their_own_smooth_moving_limit
    (G : ℝ→Cov2) (U : Set (ℝ×SpaceTimeModel)) (O : Opens ActualGraphParameterJet)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) U)
    (gN : ∀ z∈U,(G z.1 z.2).det<0)
    (gSym : ∀ z∈U,(G z.1 z.2).transpose=G z.1 z.2)
    (gLorentz : ∀ z∈U,∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (G z.1 z.2) a b=graphMinkowskiPair (L a) (L b))
    (EV : MapsTo actualGraphNativeFullJetParameterEvent O U)
    (press : ∀ z∈O,0<actualGraphNativeFullJetPressure (G z.1) z.2)
    (T : SpaceTimeModel)
    (P : Set ℝ) (Pc : IsCompact P) (t : ℕ→ℝ) (s : ℝ)
    (tP : ∀ n,t n∈P) (sP : s∈P) (ts : Tendsto t atTop (𝓝 s))
    (K : Set ActualGraphFullJet) (Kc : IsCompact K) (Kconv : Convex ℝ K) (KO : P×ˢK⊆O)
    (u : ℕ→SpaceModel→ℝ) (L : NNReal)
    (z : SpaceModel) (R d d₁ B : ℝ) (R₀ : 0<R) (R₁ : R≤1) (wide : 3*R<d) (buff : d<d₁)
    (lips : ∀ n,LipschitzOnWith L (u n) (ball z d₁))
    (uC : ∀ n,ContDiffOn ℝ 1 (u n) (ball z d₁))
    (hB : ∀ n x,x∈closedBall z d→|u n x|≤B)
    (J : ∀ n,MapsTo (actualGraphFullJetDisplay (u n)) (closedBall z d) K)
    (weak : ∀ n,∀ φ : SpaceModel→ℝ,ContDiff ℝ ∞ φ→tsupport φ⊆ball z d→
      (∫ x,stationaryGraphWeakIntegrand
        (fun x i=>actualGraphVerticalFrozenJetFlux (G (t n)) i.succ (actualGraphFullJetDisplay (u n) x))
        (actualGraphVerticalOriginalLowerSource (G (t n))∘actualGraphFullJetDisplay (u n)) φ x)=0) :
    let S := closedBall z (R/4)
    ∃ (r : ℕ→ℕ) (w : SpaceModel→ℝ),StrictMono r∧ContDiffOn ℝ ∞ w (interior S)∧
      MapsTo (actualGraphFullJetDisplay w) (interior S) K∧
      ∀ x∈interior S,
        actualGraphTiltedWrittenJetResidual
          (fun i : Ix3=>actualGraphVerticalFrozenJetFlux (G s) i.succ)
          (actualGraphVerticalOriginalLowerSource (G s))
          (actualGraphFullJetDisplay w x) (graphCoreHessian w x)=0∧
        ∀ a : ℕ→SpaceModel,Tendsto a atTop (𝓝 x)→
          Tendsto (fun n=>actualGraphFullJetDisplay (u (r n)) (a n)) atTop
            (𝓝 (actualGraphFullJetDisplay w x)) ∧
          Tendsto (fun n=>c30rLead14SignedLapseAtJointJet G T
            (t (r n),actualGraphFullJetDisplay (u (r n)) (a n))) atTop
            (𝓝 (c30rLead14SignedLapseAtJointJet G T (s,actualGraphFullJetDisplay w x))) := by
  intro S
  classical
  choose v vLip vEq using (fun n => (lips n).extend_real)
  have jetEq (n : ℕ) (x : SpaceModel) (X : x ∈ ball z d₁) :
      actualGraphFullJetDisplay (u n) x = actualGraphFullJetDisplay (v n) x :=
    c30rLead14_local_height_equality_preserves_the_native_jet <|
      (show ∀ᶠ y in 𝓝 x, y ∈ ball z d₁ from isOpen_ball.mem_nhds X).mono (fun y Y => vEq n Y)
  have subB : closedBall z d ⊆ ball z d₁ := closedBall_subset_ball buff
  have vC (n : ℕ) : ContDiffOn ℝ 1 (v n) (ball z d₁) :=
    (uC n).congr (vEq n).symm
  have vB (n : ℕ) (x : SpaceModel) (X : x ∈ closedBall z d) : |v n x| ≤ B := by
    rw [← vEq n (subB X)]
    exact hB n x X
  have vJ (n : ℕ) : MapsTo (actualGraphFullJetDisplay (v n)) (closedBall z d) K := by
    intro x X
    rw [← jetEq n x (subB X)]
    exact J n X
  have vWeak (n : ℕ) (φ : SpaceModel → ℝ) (φC : ContDiff ℝ ∞ φ) (φS : tsupport φ ⊆ ball z d) :
      (∫ x,stationaryGraphWeakIntegrand
        (fun x i=>actualGraphVerticalFrozenJetFlux (G (t n)) i.succ (actualGraphFullJetDisplay (v n) x))
        (actualGraphVerticalOriginalLowerSource (G (t n))∘actualGraphFullJetDisplay (v n)) φ x)=0 := by
    rw [← weak n φ φC φS]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases X : x ∈ tsupport φ
    · have xx := jetEq n x (ball_subset_ball buff.le (φS X))
      simp only [stationaryGraphWeakIntegrand,Function.comp_apply,xx]
    · simp [stationaryGraphWeakIntegrand,fderiv_of_notMem_tsupport ℝ X,image_eq_zero_of_notMem_tsupport X]
  obtain ⟨r,w,rr,ww,wK,law⟩ :=
    c30rLead14_lorentz_convex_chamber_controls_its_actual_weak_graphs
      G U O gS gN gSym gLorentz EV press T P Pc t s tP sP ts K Kc Kconv KO
      v L vLip z R d d₁ B R₀ R₁ wide buff vC vB vJ vWeak
  refine ⟨r,w,rr,ww,wK,fun x X => ⟨(law x X).1,?_⟩⟩
  intro a A
  have xS : x ∈ closedBall z d := closedBall_subset_closedBall (by linarith only [wide,R₀])
    (interior_subset X)
  have eq : ∀ᶠ k in atTop,
      actualGraphFullJetDisplay (v (r k)) (a k) = actualGraphFullJetDisplay (u (r k)) (a k) :=
    (A.eventually (isOpen_ball.mem_nhds (subB xS))).mono (fun k H => (jetEq (r k) (a k) H).symm)
  have both := (law x X).2 a A
  exact ⟨both.1.congr' eq,both.2.congr' (eq.mono (fun k e =>
    congrArg (fun J => c30rLead14SignedLapseAtJointJet G T (t (r k),J)) e))⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_local_lorentz_graphs_produce_their_own_smooth_moving_limit
