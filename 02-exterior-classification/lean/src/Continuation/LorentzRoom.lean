import C30RLead14SmallRoomCompactness
import C30RLead14TiltedLapseV3
import TOD4_TOD5_GRAPH_ACTUAL_THE_ONE_COMPACT_PHYSICAL_TILTED_JET_FAMILY_PRODUCES_ITS_OWN_UNIFORM_ELLIPTIC_SYMBOL_ON_A_FULL_BUFFER_R5

namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace
open Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

/-- Convexity of the actual physical first-jet room already supplies
every quotient chord on the interior ball. -/
theorem c30rLead14_every_true_chord_stays_in_the_same_convex_jet_room
    (K : Set ActualGraphFullJet) (Kconv : Convex ℝ K)
    (u : SpaceModel → ℝ) (z : SpaceModel) (R d : ℝ) (R₀ : 0 < R) (wide : 3*R < d)
    (J : MapsTo (actualGraphFullJetDisplay u) (closedBall z d) K)
    (k : Ix3) (h : ℝ) (hR : |h| < R) (x : SpaceModel) (X : x ∈ closedBall z (2*R))
    (b : ℝ) (B : b ∈ Icc (0:ℝ) 1) :
    actualGraphOriginalChord u (endUnitAxis k) h x b ∈ K := by
  have ax : ‖endUnitAxis k‖ = 1 := by
    rw [endUnitAxis_basis]
    exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one k
  have xd : ‖x-z‖ ≤ 2*R := by simpa only [mem_closedBall,dist_eq_norm] using X
  have xd' : x ∈ closedBall z d := closedBall_subset_closedBall (by linarith only [R₀,wide]) X
  have xh : x+h • endUnitAxis k ∈ closedBall z d := by
    rw [mem_closedBall,dist_eq_norm,show x+h • endUnitAxis k-z=(x-z)+h • endUnitAxis k by abel]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul,Real.norm_eq_abs,ax,mul_one]
      linarith only [xd,hR,wide])
  exact Kconv (J xd') (J xh) (sub_nonneg.mpr B.2) B.1 (sub_add_cancel 1 b)

set_option maxHeartbeats 0 in
/-- The Lorentz form on the same physical chamber produces both the
buffered elliptic symbol and all difference-quotient chords. Neither
uniform ellipticity nor a separate convexity price for the weak form
is a hypothesis. The centered room can be arbitrarily small. -/
theorem c30rLead14_lorentz_convex_chamber_controls_its_actual_weak_graphs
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
    (u : ℕ→SpaceModel→ℝ) (L : NNReal) (lips : ∀ n,LipschitzWith L (u n))
    (z : SpaceModel) (R d d₁ B : ℝ) (R₀ : 0<R) (R₁ : R≤1) (wide : 3*R<d) (buff : d<d₁)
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
  obtain ⟨V,ell,ell₀,KV,VO,ES,DS⟩ :=
    actualGraph_the_true_lorentz_parameter_chamber_pays_one_buffered_uniform_ellipticity_for_its_own_tilted_graphs
      G U O gS gN gSym gLorentz EV press P Pc K Kc KO s sP
  have chord (n : ℕ) (k : Ix3) (h : ℝ) (_ : 0 < |h|) (hR : |h| < R) :
      ∀ᵐ x ∂(volume : Measure SpaceModel), x ∈ closedBall z (2*R) →
        ∀ b ∈ Icc (0:ℝ) 1,actualGraphOriginalChord (u n) (endUnitAxis k) h x b ∈ K :=
    Eventually.of_forall (fun x X b B' =>
      c30rLead14_every_true_chord_stays_in_the_same_convex_jet_room K Kconv (u n) z R d R₀
        wide (J n) k h hR x X b B')
  obtain ⟨r,w,rr,ws,wK,law⟩ :=
    c30rLead14_same_tilted_weak_graphs_have_one_smooth_moving_jet_on_an_arbitrarily_small_buffer
      G U O gS gN EV press P Pc t s tP sP ts K Kc KO V KV VO ell ell₀ ES
      (fun a A => (DS a A).2) (fun a A => (DS a A).1) u L lips z R d d₁ B R₀ R₁ wide buff
      uC hB J chord weak
  refine ⟨r,w,rr,ws,wK,fun x X => ⟨(law x X).1,?_⟩⟩
  intro a A
  have jet := (law x X).2 a A
  exact ⟨jet,c30rLead14_moving_lapse_on_one_admissible_tilted_family G U O gS gN EV press
    T t s ts u r rr.tendsto_atTop w a x jet (KO ⟨sP,wK X⟩)⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_every_true_chord_stays_in_the_same_convex_jet_room
#print axioms EMClassification.Tod4.c30rLead14_lorentz_convex_chamber_controls_its_actual_weak_graphs
