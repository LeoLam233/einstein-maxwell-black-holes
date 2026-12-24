import TOD4_TOD5_GRAPH_ACTUAL_THE_TRUE_TILTED_METRIC_FAMILY_AND_ONE_ADMISSIBLE_CHAMBER_PRODUCE_ITS_OWN_SMOOTH_MOVING_GRAPH_LIMIT_R11

namespace EMClassification.Tod4
open Set Filter Function Metric MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

/-- The signed lapse of one physical stationary column in a common tilted
room. The metric, normal and event are read from the same parameter-jet. -/
def c30rLead14SignedLapseAtJointJet
    (G : ℝ → Cov2) (T : SpaceTimeModel) (z : ActualGraphParameterJet) : ℝ :=
  let x := actualGraphNativeFullJetEvent z.2;
  -(chartB (G z.1) x (stationaryGraphNormalCoord (G z.1) (fun _ i => z.2.2.2 i) x) T)

/-- All four actual frozen fluxes divided by the volume density are the
components of the same physical normal. The lapse is therefore jointly
smooth wherever that same metric and the same jet are admissible. -/
theorem c30rLead14_joint_signed_lapse_contDiffOn
    (G : ℝ → Cov2) (U : Set (ℝ × SpaceTimeModel)) (O : Opens ActualGraphParameterJet)
    (gs : ∀ i j, ContDiffOn ℝ ∞ (fun y : ℝ × SpaceTimeModel => G y.1 y.2 i j) U)
    (gn : ∀ y ∈ U, (G y.1 y.2).det < 0)
    (EV : MapsTo actualGraphNativeFullJetParameterEvent O U)
    (press : ∀ z ∈ O, 0 < actualGraphNativeFullJetPressure (G z.1) z.2)
    (T : SpaceTimeModel) :
    ContDiffOn ℝ ∞ (c30rLead14SignedLapseAtJointJet G T) O := by
  obtain ⟨flux, _, _, _⟩ :=
    actualGraph_one_joint_original_metric_family_pays_all_true_tilted_flux_partials_and_its_same_height_source
      G U O gs gn EV press
  let A (z : ActualGraphParameterJet) := G z.1 (actualGraphNativeFullJetEvent z.2)
  let readN (i : Ix4) (z : ActualGraphParameterJet) :=
    stationaryGraphNormalCoord (G z.1) (fun _ k => z.2.2.2 k)
      (actualGraphNativeFullJetEvent z.2) i
  have evS : ContDiff ℝ ∞ actualGraphNativeFullJetParameterEvent :=
    contDiff_fst.prodMk (actualGraph_native_cut_jet_reads_the_true_smooth_original_event.comp contDiff_snd)
  have mS (i j : Ix4) : ContDiffOn ℝ ∞ (fun z => A z i j) O :=
    (gs i j).comp evS.contDiffOn EV
  have mN (z : ActualGraphParameterJet) (Z : z ∈ O) : (A z).det < 0 :=
    gn _ (EV Z)
  have vol : ContDiffOn ℝ ∞ (fun z => Real.sqrt (-(A z).det)) O :=
    (actualMatrix_det_contDiffOn _ A mS).neg.sqrt (fun z Z => neg_ne_zero.mpr (mN z Z).ne)
  have volNZ (z : ActualGraphParameterJet) (Z : z ∈ O) :
      Real.sqrt (-(A z).det) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (neg_pos.mpr (mN z Z))
  have normal (i : Ix4) : ContDiffOn ℝ ∞ (readN i) O := by
    apply ((flux i).div vol volNZ).congr
    intro z Z
    change readN i z = Real.sqrt |(A z).det| * readN i z / Real.sqrt (-(A z).det)
    rw [abs_of_neg (mN z Z), mul_comm (Real.sqrt (-(A z).det)) (readN i z),
      mul_div_assoc, div_self (volNZ z Z), mul_one]
  have all : ContDiffOn ℝ ∞
      (fun z => ∑ i : Ix4, ∑ j : Ix4, A z i j * (readN i z * T j)) O :=
    actualGraph_smooth_sum_of_native_coefficients_on_exact_room (O : Set ActualGraphParameterJet)
      (Finset.univ : Finset Ix4) (fun i z => ∑ j : Ix4, A z i j * (readN i z * T j))
      (fun i _ =>
        actualGraph_smooth_sum_of_native_coefficients_on_exact_room (O : Set ActualGraphParameterJet)
          (Finset.univ : Finset Ix4) (fun j z => A z i j * (readN i z * T j))
          (fun j _ => (mS i j).mul ((normal i).mul (contDiffOn_const (c := T j)))))
  apply all.neg.congr
  intro z _
  exact congrArg Neg.neg
    (chartB_eval (G z.1) (actualGraphNativeFullJetEvent z.2)
      (stationaryGraphNormalCoord (G z.1) (fun _ i => z.2.2.2 i)
        (actualGraphNativeFullJetEvent z.2)) T)

/-- A moving exhaustion point retains precisely its old physical lapse on
the already selected smooth-jet subsequence. -/
theorem c30rLead14_moving_lapse_on_one_admissible_tilted_family
    (G : ℝ → Cov2) (U : Set (ℝ × SpaceTimeModel)) (O : Opens ActualGraphParameterJet)
    (gs : ∀ i j, ContDiffOn ℝ ∞ (fun y : ℝ × SpaceTimeModel => G y.1 y.2 i j) U)
    (gn : ∀ y ∈ U, (G y.1 y.2).det < 0)
    (EV : MapsTo actualGraphNativeFullJetParameterEvent O U)
    (press : ∀ z ∈ O, 0 < actualGraphNativeFullJetPressure (G z.1) z.2)
    (T : SpaceTimeModel)
    (t : ℕ → ℝ) (s : ℝ) (ts : Tendsto t atTop (𝓝 s))
    (u : ℕ → SpaceModel → ℝ) (r : ℕ → ℕ) (rr : Tendsto r atTop atTop)
    (w : SpaceModel → ℝ) (a : ℕ → SpaceModel) (x : SpaceModel)
    (J : Tendsto (fun k => actualGraphFullJetDisplay (u (r k)) (a k)) atTop
      (𝓝 (actualGraphFullJetDisplay w x)))
    (X : (s, actualGraphFullJetDisplay w x) ∈ O) :
    Tendsto (fun k => c30rLead14SignedLapseAtJointJet G T
      (t (r k), actualGraphFullJetDisplay (u (r k)) (a k))) atTop
      (𝓝 (c30rLead14SignedLapseAtJointJet G T (s, actualGraphFullJetDisplay w x))) := by
  have lc := (c30rLead14_joint_signed_lapse_contDiffOn G U O gs gn EV press T).continuousOn
  exact (lc.continuousAt (O.isOpen.mem_nhds X)).tendsto.comp ((ts.comp rr).prodMk_nhds J)

theorem c30rLead14_tilted_limit_keeps_its_own_true_moving_signed_lapse
    (G : ℝ→Cov2) (U : Set (ℝ×SpaceTimeModel)) (O : Opens ActualGraphParameterJet)
    (gS : ∀ i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceTimeModel=>G z.1 z.2 i j) U)
    (gN : ∀ z∈U,(G z.1 z.2).det<0)
    (EV : MapsTo actualGraphNativeFullJetParameterEvent O U)
    (press : ∀ z∈O,0<actualGraphNativeFullJetPressure (G z.1) z.2)
    (T : SpaceTimeModel)
    (P : Set ℝ) (Pc : IsCompact P) (t : ℕ→ℝ) (s : ℝ)
    (tP : ∀ n,t n∈P) (sP : s∈P) (ts : Tendsto t atTop (𝓝 s))
    (K : Set ActualGraphFullJet) (Kc : IsCompact K) (KO : P×ˢK⊆O)
    (V : Opens ActualGraphFullJet) (KV : K⊆V) (VO : ∀ a∈V,(s,a)∈O)
    (ell : ℝ) (ell₀ : 0<ell)
    (E : ∀ q∈P,∀ a∈K,∀ v : SpaceModel,ell*‖v‖^2≤∑ i : Ix3,
      (∑ j : Ix3,fderiv ℝ (actualGraphVerticalFrozenJetFlux (G q) i.succ) a
        (0,0,endUnitAxis j)*v j)*v i)
    (E₀ : ∀ a∈V,∀ v : SpaceModel,ell*‖v‖^2≤∑ i : Ix3,
      (∑ j : Ix3,fderiv ℝ (actualGraphVerticalFrozenJetFlux (G s) i.succ) a
        (0,0,endUnitAxis j)*v j)*v i)
    (SY : ∀ a∈V,∀ i j : Ix3,
      fderiv ℝ (actualGraphVerticalFrozenJetFlux (G s) i.succ) a (0,0,endUnitAxis j)=
      fderiv ℝ (actualGraphVerticalFrozenJetFlux (G s) j.succ) a (0,0,endUnitAxis i))
    (u : ℕ→SpaceModel→ℝ) (L : NNReal) (lips : ∀ n,LipschitzWith L (u n))
    (z : SpaceModel) (R d B : ℝ) (R₀ : 0<R) (R₁ : R≤1) (wide : 3*R<d)
    (uC : ∀ n,ContDiffOn ℝ 1 (u n) (ball z (d+1)))
    (hB : ∀ n x,x∈closedBall z d→|u n x|≤B)
    (J : ∀ n,MapsTo (actualGraphFullJetDisplay (u n)) (closedBall z d) K)
    (chord : ∀ n k,∀ h : ℝ,0 < |h| → |h| < R →
      ∀ᵐ x ∂(volume : Measure SpaceModel),x∈closedBall z (2*R) →
        ∀ b∈Icc (0:ℝ) 1,actualGraphOriginalChord (u n) (endUnitAxis k) h x b∈K)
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
  obtain ⟨r,w,rr,wS,wK,law⟩ :=
    actualGraph_the_same_tilted_physical_metrics_and_their_actual_weak_graphs_produce_one_smooth_limit_with_every_moving_first_jet
      G U O gS gN EV press P Pc t s tP sP ts K Kc KO V KV VO
      ell ell₀ E E₀ SY u L lips z R d B R₀ R₁ wide uC hB J chord weak
  refine ⟨r,w,rr,wS,wK,?_⟩
  intro x X
  refine ⟨(law x X).1,?_⟩
  intro a A
  have jet := (law x X).2 a A
  refine ⟨jet,?_⟩
  exact c30rLead14_moving_lapse_on_one_admissible_tilted_family G U O gS gN EV press
    T t s ts u r rr.tendsto_atTop w a x jet (KO ⟨sP,wK X⟩)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_joint_signed_lapse_contDiffOn
#print axioms EMClassification.Tod4.c30rLead14_moving_lapse_on_one_admissible_tilted_family
#print axioms EMClassification.Tod4.c30rLead14_tilted_limit_keeps_its_own_true_moving_signed_lapse
