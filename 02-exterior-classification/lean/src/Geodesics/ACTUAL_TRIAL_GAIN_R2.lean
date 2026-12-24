import GEODESIC_ACTUAL_LEG_TRANSPORT_R2
import GEODESIC_ACTUAL_RICCI_SCREEN_R2

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

open scoped ContDiff
noncomputable section
namespace NormalLeg
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y)

structure Trial (X Y : SpaceTimeModel) (U : ℝ → SpaceTimeModel) : Prop where
  initial : U 0 = L.srcWrite X
  terminal : U 1 = L.dstWrite Y
  perp : ∀ t ∈ Icc (0:ℝ) 1, L.bm t (L.vel t) (U t) = 0
  deriv : ∃ r : ℝ, ∀ t ∈ Icc (0:ℝ) 1, CovDerivAt L.D.G L.arc U (r • L.vel t) t

abbrev tide (U : ℝ → SpaceTimeModel) (t : ℝ) := tidal L.D.G (L.path t) (L.vel t) (U t)
def gain (U : ℝ → SpaceTimeModel) := ∫ t in (0:ℝ)..1, L.tide U t

theorem vel_cont : ContinuousOn L.vel (Icc (0:ℝ) 1) :=
  fun _ ht => (L.arc_true.velocity_jet ht).continuousAt.continuousWithinAt

theorem gamma_cont : ContinuousOn (fun t => chartGamma L.D.G (L.path t)) (Icc (0:ℝ) 1) :=
  (actualChartGamma_smooth H.g H.g_smooth H.lorentz L.D.center).continuousOn.comp
    L.path_cont (fun _ ht => L.D.sub (L.arc_true _ ht).1)

theorem applied_direction_cont {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : SpaceTimeModel → F} {s : Set SpaceTimeModel} (ho : IsOpen s)
    (h : ContDiffOn ℝ ∞ f s) {c u : ℝ → SpaceTimeModel}
    (hc : ContinuousOn c (Icc (0:ℝ) 1)) (hm : MapsTo c (Icc (0:ℝ) 1) s)
    (hu : ContinuousOn u (Icc (0:ℝ) 1)) :
    ContinuousOn (fun t => fderiv ℝ f (c t) (u t)) (Icc (0:ℝ) 1) :=
  ((h.continuousOn_fderiv_of_isOpen ho (by simp)).comp hc hm).clm_apply hu

theorem dgamma_cont {v : ℝ → SpaceTimeModel} (hv : ContinuousOn v (Icc (0:ℝ) 1)) :
    ContinuousOn (fun t => fderiv ℝ (chartGamma L.D.G) (L.path t) (v t)) (Icc (0:ℝ) 1) :=
  applied_direction_cont (F:=ConnectionSlot) (isOpen_extChartAt_target _)
    (actualChartGamma_smooth H.g H.g_smooth H.lorentz L.D.center) L.path_cont
    (fun _ ht => L.D.sub (L.arc_true _ ht).1) hv

theorem bm_cont : ContinuousOn L.bm (Icc (0:ℝ) 1) :=
  (actualChartB_smooth H.g H.g_smooth L.D.center).continuousOn.comp
    L.path_cont (fun _ ht => L.D.sub (L.arc_true _ ht).1)

variable {L} {U V : ℝ → SpaceTimeModel} {X Y A B : SpaceTimeModel}
theorem Trial.cont (hU : L.Trial X A U) : ContinuousOn U (Icc (0:ℝ) 1) := by
  obtain ⟨r,hr⟩ := hU.deriv
  intro t ht
  have h := hr t ht
  unfold CovDerivAt at h
  exact h.continuousAt.continuousWithinAt

theorem Trial.tide_cont (hU : L.Trial X A U) : ContinuousOn (L.tide U) (Icc (0:ℝ) 1) := by
  have hu := hU.cont
  have hv := L.vel_cont
  have hg := L.gamma_cont
  have h1 := ((L.dgamma_cont hu).clm_apply hv).clm_apply hv
  have h2 := ((L.dgamma_cont hv).clm_apply hv).clm_apply hu
  have h3 := (hg.clm_apply hu).clm_apply ((hg.clm_apply hv).clm_apply hv)
  have h4 := (hg.clm_apply hv).clm_apply ((hg.clm_apply hv).clm_apply hu)
  exact (L.bm_cont.clm_apply hu).clm_apply (((h1.sub h2).add h3).sub h4)

theorem Trial.gain_sum_nonneg (hn : L.world = 0)
    (hU : L.Trial X A U) (hV : L.Trial Y B V)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, LightScreen (L.bm t) (L.vel t) (U t) (V t)) :
    0 ≤ L.gain U + L.gain V := by
  have hu := hU.tide_cont.intervalIntegrable_of_Icc zero_le_one (μ:=MeasureTheory.volume)
  have hv := hV.tide_cont.intervalIntegrable_of_Icc zero_le_one (μ:=MeasureTheory.volume)
  unfold gain
  rw [← intervalIntegral.integral_add hu hv]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  exact H.written_tidal_trace_nonnegative L.D.center _ (L.D.sub (L.arc_true _ ht).1)
    _ _ _ (hs t ht) (L.arc_null hn t ht) (L.arc_causal _ ht).2

theorem shifted_trials (hn : L.world = 0)
    (hU : ParallelAlong L.D.G L.arc U) (hV : ParallelAlong L.D.G L.arc V)
    (hi : U 0 = L.srcWrite X) (hj : V 0 = L.srcWrite Y)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, LightScreen (L.bm t) (L.vel t) (U t) (V t)) (r s : ℝ) :
    let k : SpaceTimeModel := L.k1
    L.Trial X (L.dstRead (U 1) + r • k) (L.shift U r) ∧
    L.Trial Y (L.dstRead (V 1) + s • k) (L.shift V s) ∧
    0 ≤ L.gain (L.shift U r) + L.gain (L.shift V s) := by
  let k : SpaceTimeModel := L.k1
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      LightScreen (L.bm t) (L.vel t) (L.shift U r t) (L.shift V s t) :=
    (hs t ht).adjust (L.bm_symm t) (L.arc_null hn t ht) _ _
  have ha : L.Trial X (L.dstRead (U 1) + r • k) (L.shift U r) :=
    ⟨(L.shift_zero U r).trans hi,L.shift_one U r,fun t ht => (h t ht).kX,r,L.shift_deriv hU r⟩
  have hb : L.Trial Y (L.dstRead (V 1) + s • k) (L.shift V s) :=
    ⟨(L.shift_zero V s).trans hj,L.shift_one V s,fun t ht => (h t ht).kY,s,L.shift_deriv hV s⟩
  exact ⟨ha,hb,ha.gain_sum_nonneg hn hb h⟩

end NormalLeg
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.NormalLeg.vel_cont
#print axioms EMClassification.ClassificationInput.NormalLeg.gamma_cont
#print axioms EMClassification.ClassificationInput.NormalLeg.applied_direction_cont
#print axioms EMClassification.ClassificationInput.NormalLeg.dgamma_cont
#print axioms EMClassification.ClassificationInput.NormalLeg.bm_cont
#print axioms EMClassification.ClassificationInput.NormalLeg.Trial.cont
#print axioms EMClassification.ClassificationInput.NormalLeg.Trial.tide_cont
#print axioms EMClassification.ClassificationInput.NormalLeg.Trial.gain_sum_nonneg
#print axioms EMClassification.ClassificationInput.NormalLeg.shifted_trials
