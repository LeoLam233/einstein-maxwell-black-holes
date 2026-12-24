import GEODESIC_ACTUAL_SHORTCUT_R3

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


/-- A C¹ orthogonal test field with prescribed physical end values.
There is no restriction that its derivative be parallel to the ray. -/
structure ScreenTest (X Y : SpaceTimeModel) (u : ℝ → SpaceTimeModel) : Prop where
  initial : u 0 = L.srcWrite X
  terminal : u 1 = L.dstWrite Y
  perp : ∀ t ∈ Icc (0:ℝ) 1, L.bm t (L.vel t) (u t) = 0
  c1 : LegC1 u

def Dfield (u : ℝ → SpaceTimeModel) (t : ℝ) :=
  deriv u t + chartGamma L.D.G (L.path t) (u t) (L.vel t)

def netRate (u : ℝ → SpaceTimeModel) (t : ℝ) :=
  L.tide u t - L.bm t (L.Dfield u t) (L.Dfield u t)

def net (u : ℝ → SpaceTimeModel) := ∫ t in (0:ℝ)..1, L.netRate u t

variable {L} {X Y A : SpaceTimeModel} {u a U : ℝ → SpaceTimeModel}

theorem ScreenTest.tide_cont (hU : L.ScreenTest X A U) : ContinuousOn (L.tide U) (Icc (0:ℝ) 1) := by
  have hu := hU.c1.cont
  have hv := L.vel_cont
  have hg := L.gamma_cont
  have h1 := ((L.dgamma_cont hu).clm_apply hv).clm_apply hv
  have h2 := ((L.dgamma_cont hv).clm_apply hv).clm_apply hu
  have h3 := (hg.clm_apply hu).clm_apply ((hg.clm_apply hv).clm_apply hv)
  have h4 := (hg.clm_apply hv).clm_apply ((hg.clm_apply hv).clm_apply hu)
  exact (L.bm_cont.clm_apply hu).clm_apply (((h1.sub h2).add h3).sub h4)



theorem Trial.asTest (h : L.Trial X Y u) : L.ScreenTest X Y u :=
  ⟨h.initial,h.terminal,h.perp,h.c1⟩

theorem ScreenTest.net_cont (h : L.ScreenTest X Y u) : ContinuousOn (L.netRate u) (Icc (0:ℝ) 1) := by
  have hd : ContinuousOn (L.Dfield u) (Icc (0:ℝ) 1) :=
    h.c1.dcont.add ((L.gamma_cont.clm_apply h.c1.cont).clm_apply L.vel_cont)
  exact h.tide_cont.sub ((L.bm_cont.clm_apply hd).clm_apply hd)

theorem ScreenTest.zero_slot (h : L.ScreenTest X Y u)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    speedSlot L.D.G ((L.path t,L.vel t),(u t,deriv u t)) = 0 := by
  have hg := (L.connection_near t ht).self_of_nhds
  have hx : HasDerivAt L.path (L.vel t) t := L.arc_true.position_jet ht
  have hk : CovDerivAt L.D.G L.arc L.vel 0 t := L.arc_true.velocity_parallel t ht
  change HasDerivAt L.vel (0 - chartGamma L.D.G (L.path t) (L.vel t) (L.vel t)) t at hk
  have hm := hg.pair_deriv hx rfl hk (h.c1.diff t ht).hasDerivAt
  rw [sub_add_cancel,map_zero,zero_apply,zero_add] at hm
  have he : EqOn (fun s => L.bm s (L.vel s) (u s)) (fun _ => (0:ℝ)) (Icc (0:ℝ) 1) :=
    fun _ hs => h.perp _ hs
  have hd := LegC1.unique ht he hm (hasDerivAt_const t (0:ℝ))
  change L.bm t (deriv u t + chartGamma L.D.G (L.path t) (u t) (L.vel t)) (L.vel t) = 0
  rw [L.bm_symm,hg.torsion (u t) _]
  exact hd

set_option maxRecDepth 3000 in
set_option maxHeartbeats 550000 in
theorem ScreenTest.boundary_deriv (h : L.ScreenTest X Y u) (ha : LegC1 a)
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


theorem ScreenTest.mixed_index (h : L.ScreenTest X Y u) (ha : LegC1 a)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    L.mixed u a t = deriv (L.boundary u a) t - L.netRate u t := by
  have hg := L.connection_near t ht
  rw [mixed,mixedSlot_index hg.self_of_nhds hg,(h.boundary_deriv ha t ht).deriv]
  unfold netRate Dfield bm tide
  ring

/-- Keep both coordinate accelerations fixed, correcting only the
interior by a multiple of a parallel dual field. -/
theorem ScreenTest.prescribe_boundary (h : L.ScreenTest X Y u) (a₀ a₁ : SpaceTimeModel)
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

theorem ScreenTest.negative_second (h : L.ScreenTest X Y u)     (a₀ a₁ : SpaceTimeModel)
    (hneg : L.pointBoundary 1 (u 1) a₁ < L.pointBoundary 0 (u 0) a₀ + L.net u) :
    ∃ a : ℝ → SpaceTimeModel, LegC1 a ∧ a 0 = a₀ ∧ a 1 = a₁ ∧
      ∀ t ∈ Icc (0:ℝ) 1, L.mixed u a t < 0 := by
  obtain ⟨b,hb,h₀,h₁,hdb⟩ := LegC1.pay h.net_cont
    (L.pointBoundary 0 (u 0) a₀) (L.pointBoundary 1 (u 1) a₁)
  obtain ⟨a,ha,ha₀,ha₁,hq⟩ := h.prescribe_boundary a₀ a₁ hb h₀ h₁
  refine ⟨a,ha,ha₀,ha₁,fun t ht => ?_⟩
  have he := LegC1.unique ht hq (h.boundary_deriv ha t ht) (hdb t ht)
  rw [h.mixed_index ha t ht,(h.boundary_deriv ha t ht).deriv,he]
  unfold net at hneg
  linarith only [hneg]


end NormalLeg
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.NormalLeg.ScreenTest.tide_cont
#print axioms EMClassification.ClassificationInput.NormalLeg.Trial.asTest
#print axioms EMClassification.ClassificationInput.NormalLeg.ScreenTest.net_cont
#print axioms EMClassification.ClassificationInput.NormalLeg.ScreenTest.zero_slot
#print axioms EMClassification.ClassificationInput.NormalLeg.ScreenTest.boundary_deriv
#print axioms EMClassification.ClassificationInput.NormalLeg.ScreenTest.mixed_index
#print axioms EMClassification.ClassificationInput.NormalLeg.ScreenTest.prescribe_boundary
#print axioms EMClassification.ClassificationInput.NormalLeg.ScreenTest.negative_second
