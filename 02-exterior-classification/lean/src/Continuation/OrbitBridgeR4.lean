import C30RLead14TiltedLapseV3
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_SMOOTH_TILTED_LIMIT_OF_THE_WRITTEN_EQUATION_PUSHES_EACH_ZERO_LAPSE_HEIGHT_HIGHER_ON_ITS_ORIGINAL_AFFINE_ORBIT_R4

namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

theorem c30rLead14_joint_signed_lapse_reads_the_same_physical_graph
    (G : ℝ → Cov2) (s : ℝ) (T : SpaceTimeModel) (w : SpaceModel → ℝ) (y : SpaceModel) :
    c30rLead14SignedLapseAtJointJet G T (s,actualGraphFullJetDisplay w y) =
      -chartB (G s) (actualGraphTiltedRepackImmersion w y)
        (stationaryGraphNormalCoord (G s) (actualGraphVerticalPhysicalSlope w)
          (actualGraphTiltedRepackImmersion w y)) T := by
  unfold c30rLead14SignedLapseAtJointJet actualGraphNativeFullJetEvent
    actualGraphFullJetDisplay actualGraphTiltedRepackImmersion actualGraphVerticalPhysicalSlope
  rfl

set_option maxHeartbeats 0 in
/-- At the clustered original event, the translating Killing flow carries
the limit patch to a strictly higher bad height of **the same stationary
orbit**. The metric family and the moving jet alone provide convergence
of the actual lapse. Explicit hypotheses tie the finite approximating
jets to their own original graph height and lapse, not just to arbitrary
quantities with the desired limits.
-/
theorem c30rLead14_same_native_tilted_jet_moves_the_bad_height_up
    {Y : Type*} [PseudoMetricSpace Y]
    (u L : ℕ → Y → ℝ) (ε : ℕ → ℝ) (e₀ : ∀ k,0 < ε k)
    (i : ℕ → ℕ) (ic : Tendsto i atTop atTop)
    (j : ℕ → ℕ) (jc : Tendsto j atTop atTop)
    (G : ℝ → Cov2) (U : Set (ℝ × SpaceTimeModel)) (O : Opens ActualGraphParameterJet)
    (gs : ∀ k l, ContDiffOn ℝ ∞ (fun p : ℝ × SpaceTimeModel => G p.1 p.2 k l) U)
    (gn : ∀ p ∈ U, (G p.1 p.2).det < 0)
    (EV : MapsTo actualGraphNativeFullJetParameterEvent O U)
    (hp : ∀ p ∈ O, 0 < actualGraphNativeFullJetPressure (G p.1) p.2)
    (s : ℝ) (t : ℕ → ℝ) (ts : Tendsto t atTop (𝓝 s))
    (v : SpaceModel) (V : SpaceTimeModel → SpaceTimeModel)
    (M : Set SpaceTimeModel) (Mo : IsOpen M)
    (MU : MapsTo (fun p => (s,p)) M U) (C : ChartCone (G s) M V)
    (sym : ∀ p,(G s p).transpose = G s p)
    (conn : ∀ p ∈ M,MetricConnectionAt (G s) p)
    (dim : Module.finrank ℝ SpaceTimeModel = 4)
    (ng : ∀ p ∈ M,∀ n,(∀ l,chartB (G s) p l n = 0) → n = 0)
    (A : SpaceModel → Matrix Ix4 Ix4 ℝ)
    (stat : ∀ p ∈ M,G s p = A (actualGraphAffineTiltedOldSpatialRead v (actualAxisRepack p)))
    (Vtime : ∀ p ∈ M, chartB (G s) p (eAxis 0) (eAxis 0) < 0)
    (R : ℝ) (R₀ : 0 < R)
    (w : SpaceModel → ℝ) (wₐ : ℕ → SpaceModel → ℝ)
    (wc : ContDiffOn ℝ ∞ w (ball (0 : SpaceModel) R))
    (WM : MapsTo (actualGraphTiltedRepackImmersion w) (ball (0 : SpaceModel) R) M)
    (WO : ∀ y ∈ ball (0 : SpaceModel) R,(s,actualGraphFullJetDisplay w y) ∈ O)
    (law : ∀ y ∈ ball (0 : SpaceModel) R,actualGraphTiltedWrittenJetResidual
      (fun a : Ix3 => actualGraphVerticalFrozenJetFlux (G s) a.succ)
      (actualGraphVerticalOriginalLowerSource (G s))
      (actualGraphFullJetDisplay w y) (graphCoreHessian w y) = 0)
    (jets : ∀ y ∈ ball (0 : SpaceModel) R, ∀ a : ℕ → SpaceModel, Tendsto a atTop (𝓝 y) →
      Tendsto (fun k => actualGraphFullJetDisplay (wₐ (j k)) (a k)) atTop
        (𝓝 (actualGraphFullJetDisplay w y)))
    (base : SpaceModel → Y) (baseC : Continuous base) (h : ℝ)
    (pos : ∀ n y, 0 ≤ L n y) :
    let X := fun q : ℝ × SpaceModel => (base (actualGraphAffineTiltedOldSpatialRead v q),h+q.1)
    (∀ᶠ k in atTop, ∀ y ∈ ball (0 : SpaceModel) R,
      (X (wₐ (j k) y,y)).2 = u (i k) ((X (wₐ (j k) y,y)).1)) →
    (∀ᶠ k in atTop, ∀ y ∈ ball (0 : SpaceModel) R,
      L (i k) ((X (wₐ (j k) y,y)).1) =
        c30rLead14SignedLapseAtJointJet G (actualGraphAffineTiltedKillingColumn v)
          (t (j k),actualGraphFullJetDisplay (wₐ (j k)) y)) →
    (∃ a : ℕ → SpaceModel,Tendsto a atTop (𝓝 0) ∧
      Tendsto (fun k => u (i k) ((X (wₐ (j k) (a k),a k)).1)) atTop (𝓝 h) ∧
      Tendsto (fun k => L (i k) ((X (wₐ (j k) (a k),a k)).1)) atTop (𝓝 0)) →
    ∃ h' ∈ graphZeroLapseHeights u L ε (base 0), h < h' := by
  intro X same read bad
  let S := ball (0 : SpaceModel) R
  let T := actualGraphAffineTiltedKillingColumn v
  have inS (y : SpaceModel) (Y : y ∈ S) (a : ℕ → SpaceModel)
      (aL : Tendsto a atTop (𝓝 y)) : ∀ᶠ k in atTop, a k ∈ S :=
    aL.eventually (isOpen_ball.mem_nhds Y)
  have evalHeight : Continuous (fun j : ActualGraphFullJet => j.2.1) :=
    continuous_fst.comp continuous_snd
  have wh (y : SpaceModel) (Y : y ∈ S) (a : ℕ → SpaceModel) (aL : Tendsto a atTop (𝓝 y)) :
      Tendsto (fun k => wₐ (j k) (a k)) atTop (𝓝 (w y)) := by
    exact evalHeight.continuousAt.tendsto.comp (jets y Y a aL)
  obtain ⟨a,aL,ah,aZ⟩ := bad
  have zS : (0 : SpaceModel) ∈ S := mem_ball_self R₀
  have ha : Tendsto (fun k => h + wₐ (j k) (a k)) atTop (𝓝 h) := by
    refine ah.congr' ?_
    filter_upwards [same,inS 0 zS a aL] with k K Y
    exact (K _ Y).symm
  have w0 : w 0 = 0 := by
    have H0 : Tendsto (fun k => h + wₐ (j k) (a k)) atTop (𝓝 (h+w 0)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => h) atTop (𝓝 h)).add (wh 0 zS a aL)
    have E : h+w 0=h := tendsto_nhds_unique H0 ha
    exact add_left_cancel (E.trans (add_zero h).symm)
  have Xc : Continuous X := by
    change Continuous (fun q : ℝ × SpaceModel =>
      (base (q.2 + q.1 • v),h+q.1))
    exact (baseC.comp (continuous_snd.add (continuous_fst.smul continuous_const))).prodMk
      (continuous_const.add continuous_fst)
  have gLim (j k : Ix4) : ContDiffOn ℝ ∞ (fun p => G s p j k) M :=
    (gs j k).comp (contDiffOn_const.prodMk contDiffOn_id) MU
  have lapse (y : SpaceModel) (Y : y ∈ S) (b : ℕ → SpaceModel) (bL : Tendsto b atTop (𝓝 y)) :
      Tendsto (fun k => L (i k) ((X (wₐ (j k) (b k),b k)).1)) atTop
        (𝓝 (-chartB (G s) (actualGraphTiltedRepackImmersion w y)
          (stationaryGraphNormalCoord (G s) (actualGraphVerticalPhysicalSlope w)
            (actualGraphTiltedRepackImmersion w y)) T)) := by
    rw [← c30rLead14_joint_signed_lapse_reads_the_same_physical_graph G s T w y]
    refine (c30rLead14_moving_lapse_on_one_admissible_tilted_family G U O gs gn EV hp
      T t s ts wₐ j jc w b y (jets y Y b bL) (WO y Y)).congr' ?_
    filter_upwards [read, inS y Y b bL] with k H Y'
    exact (H _ Y').symm
  have ds (q : SpaceTimeModel) (Q : q ∈ M) : (G s q).det < 0 := gn (s,q) (MU Q)
  have ps (y : SpaceModel) (Y : y ∈ S) :
      0 < actualGraphNativeFullJetPressure (G s) (actualGraphFullJetDisplay w y) :=
    hp (s,actualGraphFullJetDisplay w y) (WO y Y)
  have xc (y : SpaceModel) (_ : y ∈ S) : ContinuousAt X (w y,y) := Xc.continuousAt
  have val (y : SpaceModel) (Y : y ∈ S) : Tendsto (fun k=> wₐ (j k) y) atTop (𝓝 (w y)) :=
    wh y Y (fun _ => y) tendsto_const_nhds
  have belong (y : SpaceModel) (Y : y ∈ S) :
      ∀ᶠ k in atTop,(X (wₐ (j k) y,y)).2=u (i k) ((X (wₐ (j k) y,y)).1) :=
    same.mono (fun _ K => K y Y)
  have nonneg (y : SpaceModel) (_ : y ∈ S) :
      ∀ᶠ k in atTop, 0≤L (i k) ((X (wₐ (j k) y,y)).1) :=
    Eventually.of_forall (fun k => pos (i k) ((X (wₐ (j k) y,y)).1))
  have az : ∃ b : ℕ → SpaceModel,Tendsto b atTop (𝓝 0) ∧
      Tendsto (fun k=>L (i k) ((X (wₐ (j k) (b k),b k)).1)) atTop (𝓝 0) := ⟨a,aL,aZ⟩
  exact @actualGraph_the_same_written_tilted_limit_and_true_moving_bad_roots_advance_the_original_bad_height
    Y _ u L ε e₀ i ic (G s) v M Mo V C gLim sym ds conn dim ng A stat
    Vtime R R₀ w wc w0 WM ps law base h (fun k => wₐ (j k))
    xc val belong lapse nonneg az

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rLead14_joint_signed_lapse_reads_the_same_physical_graph
#print axioms EMClassification.Tod4.c30rLead14_same_native_tilted_jet_moves_the_bad_height_up
