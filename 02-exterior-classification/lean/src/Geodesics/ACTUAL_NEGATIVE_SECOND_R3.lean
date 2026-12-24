import GEODESIC_ACTUAL_LEG_C1
import GEODESIC_ACTUAL_TRIAL_GAIN_R2
import GEODESIC_ACTUAL_SECOND_SPEED

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
namespace NormalLeg
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y)

variable {u v : ℝ → SpaceTimeModel}

theorem connection_near (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᶠ y in 𝓝 (L.path t), MetricConnectionAt L.D.G y :=
  ((isOpen_extChartAt_target L.D.center).eventually_mem (L.D.sub (L.arc_true t ht).1)).mono
    (fun y hy => actualMetricConnectionAt H.g H.g_smooth H.lorentz L.D.center y hy)

theorem c1_of_rate {r : ℝ} (hu : ∀ t ∈ Icc (0:ℝ) 1,
    CovDerivAt L.D.G L.arc u (r • L.vel t) t) : LegC1 u := by
  have hc : ContinuousOn u (Icc (0:ℝ) 1) := by
    intro t ht
    have h := hu t ht
    unfold CovDerivAt at h
    exact h.continuousAt.continuousWithinAt
  exact LegC1.mk' (((continuousOn_const (c:=r)).smul L.vel_cont).sub
    ((L.gamma_cont.clm_apply L.vel_cont).clm_apply hc)) hu

theorem c1_of_parallel (hu : ParallelAlong L.D.G L.arc u) : LegC1 u :=
  L.c1_of_rate (r:=0) (fun t ht => by rw [zero_smul];exact hu t ht)

theorem vel_c1 : LegC1 L.vel := L.c1_of_parallel L.arc_true.velocity_parallel

theorem gamma_c1 (hu : LegC1 u) (hv : LegC1 v) :
    LegC1 (fun t => chartGamma L.D.G (L.path t) (u t) (v t)) := by
  have h1 := ((L.dgamma_cont L.vel_cont).clm_apply hu.cont).clm_apply hv.cont
  have h2 := (L.gamma_cont.clm_apply hu.dcont).clm_apply hv.cont
  have h3 := (L.gamma_cont.clm_apply hu.cont).clm_apply hv.dcont
  refine LegC1.mk' ((h1.add h2).add h3) (fun t ht => ?_)
  exact (L.connection_near t ht).self_of_nhds.gamma_deriv
    (L.arc_true.position_jet ht) rfl (hu.diff t ht).hasDerivAt (hv.diff t ht).hasDerivAt

theorem pair_c1 (hu : LegC1 u) (hv : LegC1 v) :
    LegC1 (fun t => L.bm t (u t) (v t)) := by
  have h1 := hu.dcont.add ((L.gamma_cont.clm_apply L.vel_cont).clm_apply hu.cont)
  have h2 := hv.dcont.add ((L.gamma_cont.clm_apply L.vel_cont).clm_apply hv.cont)
  refine LegC1.mk' (((L.bm_cont.clm_apply h1).clm_apply hv.cont).add
    ((L.bm_cont.clm_apply hu.cont).clm_apply h2)) (fun t ht => ?_)
  exact (L.connection_near t ht).self_of_nhds.pair_deriv
    (L.arc_true.position_jet ht) rfl (hu.diff t ht).hasDerivAt (hv.diff t ht).hasDerivAt

theorem dual_section :
    ∃ N : ℝ → SpaceTimeModel, LegC1 N ∧
      ∀ t ∈ Icc (0:ℝ) 1, L.bm t (L.vel t) (N t) = 1 := by
  let p := H.coverPoint x0 x
  let T : SpaceTimeModel := H.timeDirection p
  let B : ChartBilinear := H.g p
  let k : SpaceTimeModel := L.k0
  have hT : B k T < 0 := L.k0_causal.2
  obtain ⟨N,hN,hn⟩ := L.parallel_section ((B k T)⁻¹ • T)
  refine ⟨N,L.c1_of_parallel hn,fun t ht => ?_⟩
  have hk : ParallelAlong L.D.G L.arc L.vel := L.arc_true.velocity_parallel
  rw [L.pair_parallel hk hn t ht,hN,L.src_pair_k]
  change B k ((B k T)⁻¹ • T) = 1
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hT.ne]

variable {L} {X Y : SpaceTimeModel}

theorem Trial.c1 (h : L.Trial X Y u) : LegC1 u := by
  obtain ⟨r,hr⟩ := h.deriv
  exact L.c1_of_rate hr

end NormalLeg
end
end ClassificationInput
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
namespace NormalLeg
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y)

def covSecond (u a : ℝ → SpaceTimeModel) (t : ℝ) :=
  a t + chartGamma L.D.G (L.path t) (u t) (u t)
def boundary (u a : ℝ → SpaceTimeModel) (t : ℝ) :=
  L.bm t (L.vel t) (L.covSecond u a t)
def pointBoundary (t : ℝ) (v a : SpaceTimeModel) :=
  L.bm t (L.vel t) (a + chartGamma L.D.G (L.path t) v v)
abbrev mixed (u a : ℝ → SpaceTimeModel) (t : ℝ) :=
  mixedSlot L.D.G (L.path t) (L.vel t) (u t) (_root_.deriv u t) (a t) (_root_.deriv a t)

variable {L} {X Y : SpaceTimeModel} {u a : ℝ → SpaceTimeModel}

theorem Trial.zero_slot (h : L.Trial X Y u) (hn : L.world = 0)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    speedSlot L.D.G ((L.path t,L.vel t),(u t,_root_.deriv u t)) = 0 := by
  obtain ⟨r,hr⟩ := h.deriv
  have hu := hr t ht
  unfold CovDerivAt at hu
  have eq : _root_.deriv u t + chartGamma L.D.G (L.path t) (u t) (L.vel t) = r • L.vel t := by
    rw [(L.connection_near t ht).self_of_nhds.torsion (u t) _,hu.deriv]
    exact sub_add_cancel _ _
  change L.bm t (_root_.deriv u t + chartGamma L.D.G (L.path t) (u t) (L.vel t)) (L.vel t) = 0
  have hz : L.bm t (L.vel t) (L.vel t) = 0 := L.arc_null hn t ht
  rw [eq,map_smul,smul_apply,hz,smul_zero]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 550000 in
theorem Trial.boundary_deriv (h : L.Trial X Y u) (ha : LegC1 a)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (L.boundary u a)
      (L.bm t (accSlot L.D.G (L.path t) (L.vel t) (u t) (_root_.deriv u t) (a t) (_root_.deriv a t))
        (L.vel t)) t := by
  have hg := (L.connection_near t ht).self_of_nhds
  have hx : HasDerivAt L.path (L.vel t) t := L.arc_true.position_jet ht
  have hγ := hg.gamma_deriv hx rfl
    (h.c1.diff t ht).hasDerivAt (h.c1.diff t ht).hasDerivAt
  have hk : CovDerivAt L.D.G L.arc L.vel 0 t := L.arc_true.velocity_parallel t ht
  change HasDerivAt L.vel (0 - chartGamma L.D.G (L.path t) (L.vel t) (L.vel t)) t at hk
  have hm := hg.pair_deriv hx rfl hk
    ((ha.diff t ht).hasDerivAt.add hγ)
  rw [sub_add_cancel,map_zero,zero_apply,zero_add] at hm
  rw [L.bm_symm t _ (L.vel t)]
  unfold accSlot
  exact hm

theorem Trial.mixed_index (h : L.Trial X Y u) (hn : L.world = 0) (ha : LegC1 a)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    L.mixed u a t = _root_.deriv (L.boundary u a) t - L.tide u t := by
  have hg := L.connection_near t ht
  obtain ⟨r,hr⟩ := h.deriv
  have hu := hr t ht
  unfold CovDerivAt at hu
  have eq : _root_.deriv u t + chartGamma L.D.G (L.path t) (u t) (L.vel t) = r • L.vel t := by
    rw [hg.self_of_nhds.torsion (u t) _,hu.deriv]
    exact sub_add_cancel _ _
  have hz : L.bm t (r • L.vel t) (r • L.vel t) = 0 := by
    have hk : L.bm t (L.vel t) (L.vel t) = 0 := L.arc_null hn t ht
    simp only [map_smul,smul_apply,hk,smul_zero]
  rw [mixed,mixedSlot_index hg.self_of_nhds hg,eq,(h.boundary_deriv ha t ht).deriv]
  unfold bm at hz
  rw [hz,zero_sub,neg_add_eq_sub]

/-- Keep both coordinate accelerations fixed, correcting only the
interior by a multiple of a parallel dual field. -/
theorem Trial.prescribe_boundary (h : L.Trial X Y u) (a₀ a₁ : SpaceTimeModel)
    {b : ℝ → ℝ} (hb : LegC1 b)
    (hb₀ : b 0 = L.pointBoundary 0 (u 0) a₀) (hb₁ : b 1 = L.pointBoundary 1 (u 1) a₁) :
    ∃ a : ℝ → SpaceTimeModel, LegC1 a ∧ a 0 = a₀ ∧ a 1 = a₁ ∧
      EqOn (L.boundary u a) b (Icc (0:ℝ) 1) := by
  obtain ⟨N,hN,hdual⟩ := L.dual_section
  let d := fun t : ℝ => ((1:ℝ)-t) • a₀ + t • a₁
  have hd : LegC1 d := LegC1.linear _ _
  have hq : LegC1 (L.boundary u d) :=
    L.pair_c1 L.vel_c1 (hd.add (L.gamma_c1 h.c1 h.c1))
  let c := fun t => b t - L.boundary u d t
  have hc : LegC1 c := hb.sub hq
  have hd₀ : d 0 = a₀ := by simp [d]
  have hd₁ : d 1 = a₁ := by simp [d]
  have h₀ : c 0 = 0 := by unfold c;rw [hb₀,boundary,covSecond,hd₀];exact sub_self _
  have h₁ : c 1 = 0 := by unfold c;rw [hb₁,boundary,covSecond,hd₁];exact sub_self _
  refine ⟨fun t => d t + c t • N t,hd.add (hc.smul hN),?_,?_,?_⟩
  · dsimp only
    rw [hd₀,h₀,zero_smul,add_zero]
  · dsimp only
    rw [hd₁,h₁,zero_smul,add_zero]
  intro t ht
  unfold boundary covSecond
  rw [add_right_comm,map_add,map_smul,hdual t ht,smul_eq_mul,mul_one]
  change L.boundary u d t + (b t - L.boundary u d t) = b t
  ring

theorem Trial.negative_second (h : L.Trial X Y u) (hn : L.world = 0)
    (a₀ a₁ : SpaceTimeModel)
    (hneg : L.pointBoundary 1 (u 1) a₁ < L.pointBoundary 0 (u 0) a₀ + L.gain u) :
    ∃ a : ℝ → SpaceTimeModel, LegC1 a ∧ a 0 = a₀ ∧ a 1 = a₁ ∧
      ∀ t ∈ Icc (0:ℝ) 1, L.mixed u a t < 0 := by
  obtain ⟨b,hb,h₀,h₁,hdb⟩ := LegC1.pay h.tide_cont
    (L.pointBoundary 0 (u 0) a₀) (L.pointBoundary 1 (u 1) a₁)
  obtain ⟨a,ha,ha₀,ha₁,hq⟩ := h.prescribe_boundary a₀ a₁ hb h₀ h₁
  refine ⟨a,ha,ha₀,ha₁,fun t ht => ?_⟩
  have he := LegC1.unique ht hq (h.boundary_deriv ha t ht) (hdb t ht)
  rw [h.mixed_index hn ha t ht,(h.boundary_deriv ha t ht).deriv,he]
  unfold gain at hneg
  linarith only [hneg]

end NormalLeg
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.NormalLeg.connection_near
#print axioms EMClassification.ClassificationInput.NormalLeg.c1_of_rate
#print axioms EMClassification.ClassificationInput.NormalLeg.c1_of_parallel
#print axioms EMClassification.ClassificationInput.NormalLeg.vel_c1
#print axioms EMClassification.ClassificationInput.NormalLeg.gamma_c1
#print axioms EMClassification.ClassificationInput.NormalLeg.pair_c1
#print axioms EMClassification.ClassificationInput.NormalLeg.dual_section
#print axioms EMClassification.ClassificationInput.NormalLeg.Trial.c1
#print axioms EMClassification.ClassificationInput.NormalLeg.Trial.zero_slot
#print axioms EMClassification.ClassificationInput.NormalLeg.Trial.boundary_deriv
#print axioms EMClassification.ClassificationInput.NormalLeg.Trial.mixed_index
#print axioms EMClassification.ClassificationInput.NormalLeg.Trial.prescribe_boundary
#print axioms EMClassification.ClassificationInput.NormalLeg.Trial.negative_second
