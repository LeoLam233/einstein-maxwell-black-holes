import GEODESIC_ACTUAL_STATIONARY_ACCELERATION_R4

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
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x : actualPathClassCover x0} {p : M} {v W : SpaceTimeModel} {c d : ℝ → M}

theorem PhysicalJet2.congr (h : H.PhysicalJet2 p v W c) (he : d =ᶠ[𝓝 0] c) :
    H.PhysicalJet2 p v W d := by
  refine ⟨he.self_of_nhds.trans h.val,h.cont.congr he.symm,?_⟩
  intro q hq
  obtain ⟨a,hj,ha⟩ := h.read q hq
  exact ⟨a,hj.congr (he.fun_comp _),ha⟩

theorem physicalJet2_exists (H : ClassificationInput (M:=M) (S:=S))
    (p : M) (v W : SpaceTimeModel) :
    ∃ c : ℝ → M, H.PhysicalJet2 p v W c := by
  let e := extChartAt STModel p
  let z := e p
  let a := W + (geodesicField (coordTensor H.g p) (z,v)).2
  let y := fun s : ℝ => (z + s • v) + (0 + s^2 • ((1/2:ℝ) • a))
  have hy : ActualJet2 y 0 v a := by
    have h := (ActualJet2.affine z v 0).add (ActualJet2.quadratic 0 ((1/2:ℝ) • a))
    rw [add_zero,zero_add,smul_smul,show (2:ℝ) * (1/2) = 1 by norm_num,one_smul] at h
    exact h
  have h0 : y 0 = z := by simp [y]
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hz : y 0 ∈ e.target := by rw [h0];exact e.map_source hp
  have hc := ((continuousOn_extChartAt_symm p).continuousAt
    ((isOpen_extChartAt_target p).mem_nhds hz)).comp hy.first.continuousAt
  have hval : (e.symm ∘ y) 0 = p := (congrArg e.symm h0).trans (e.left_inv hp)
  have he : e ∘ (e.symm ∘ y) =ᶠ[𝓝 0] y :=
    (hy.first.continuousAt.eventually ((isOpen_extChartAt_target p).eventually_mem hz)).mono
      (fun _ h => e.right_inv h)
  refine ⟨e.symm ∘ y,H.physicalJet_of_center hval hc (hy.congr he) ?_⟩
  exact add_sub_cancel_right _ _

structure CoverJet2 (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside)
    (x : actualPathClassCover x0) (v W : SpaceTimeModel) (u : ℝ → actualPathClassCover x0) : Prop where
  val : u 0 = x
  cont : ContinuousAt u 0
  phys : H.PhysicalJet2 (H.coverPoint x0 x) v W (H.coverPoint x0 ∘ u)

theorem NormalStation.lift_second (D : H.NormalStation x0) (hx : x ∈ D.site)
    (h : H.PhysicalJet2 (H.coverPoint x0 x) v W c) :
    ∃ u, H.CoverJet2 x0 x v W u := by
  let y := D.chart ∘ c
  have hy0 : y 0 = D.coord x := congrArg D.chart h.val
  have hp : c 0 ∈ D.chart.source := by rw [h.val];exact D.at_source hx
  have hy : ContinuousAt y 0 := ((continuousOn_extChartAt D.center).continuousAt
    ((isOpen_extChartAt_source D.center).mem_nhds hp)).comp h.cont
  have hO : y 0 ∈ D.O := by rw [hy0];exact D.B.point_mem (D.point hx)
  have hl : ContinuousAt D.lift (y 0) := D.cont.continuousAt (D.openO.mem_nhds hO)
  have he : H.coverPoint x0 ∘ (D.lift ∘ y) =ᶠ[𝓝 0] c := by
    filter_upwards [hy.eventually (D.openO.eventually_mem hO),
      h.cont.eventually ((isOpen_extChartAt_source D.center).eventually_mem hp)] with s hs ht
    exact (D.project _ hs).trans (D.chart.left_inv ht)
  exact ⟨D.lift ∘ y,(congrArg D.lift hy0).trans (D.back x hx),hl.comp hy,h.congr he⟩

theorem coverJet2_exists (H : ClassificationInput (M:=M) (S:=S))
    (x0 : H.outside) (x : actualPathClassCover x0) (v W : SpaceTimeModel) :
    ∃ u, H.CoverJet2 x0 x v W u := by
  obtain ⟨D,hx⟩ := H.normalStation_exists x0 x
  obtain ⟨c,hc⟩ := H.physicalJet2_exists (H.coverPoint x0 x) v W
  exact D.lift_second hx hc

variable {R : ℝ} {y : actualPathClassCover x0}

theorem sphereLift_jet2 (hR : H.R < R) (t : ℝ)
    (L : ActualEndUnitSphere → actualPathClassCover x0) (hL : Continuous L)
    (he : ∀ a, H.coverPoint x0 (L a) = H.tailSweep (t,R • a.val))
    (a : ActualEndUnitSphere) (v : SpaceModel) (hv : inner ℝ a.val v = 0) :
    ∃ u, H.CoverJet2 x0 (L a) (H.tailSpatial t (R • a.val) v)
        (H.framePush t (H.selectedEnd.ι (R • a.val)) (H.endSphereAcc R a v)) u ∧
      ∀ s, u s ∈ range L := by
  let w := R⁻¹ • v
  have hw : inner ℝ a.val w = 0 := by unfold w;rw [real_inner_smul_right,hv,mul_zero]
  let b := actualSphereVariation a w hw
  have h0 : (L ∘ b) 0 = L a := congrArg L (actualSphereVariation_zero a w hw)
  have hcont : ContinuousAt (L ∘ b) 0 := hL.continuousAt.comp (actualSphereVariation_cont a w hw)
  refine ⟨L ∘ b,⟨h0,hcont,?_⟩,fun s => mem_range_self (b s)⟩
  rw [he a]
  exact (sphereMotion_physical hR a t v).congr (Eventually.of_forall fun s => he (b s))

theorem GoodSphere.lifted_boundary (h : H.GoodSphere R) (t : ℝ)
    (L : ActualEndUnitSphere → actualPathClassCover x0) (hL : Continuous L)
    (he : ∀ a, H.coverPoint x0 (L a) = H.tailSweep (t,R • a.val))
    (a : ActualEndUnitSphere) (k : SpaceTimeModel)
    (hk : H.g (H.coverPoint x0 (L a)) k k = 0)
    (hn : ∀ w, inner ℝ a.val w = 0 →
      H.g (H.coverPoint x0 (L a)) k (H.tailSpatial t (R • a.val) w) = 0)
    (hβ : H.g (H.coverPoint x0 (L a)) k (H.tailSpatial t (R • a.val) a.val) ≠ 0)
    (v : SpaceModel) (hv : inner ℝ a.val v = 0) (hvn : v ≠ 0) :
    ∃ W u, H.CoverJet2 x0 (L a) (H.tailSpatial t (R • a.val) v) W u ∧
      (∀ s, u s ∈ range L) ∧
      (H.g (H.coverPoint x0 (L a)) k (H.tailSpatial t (R • a.val) a.val) < 0 →
        0 < H.g (H.coverPoint x0 (L a)) k W) ∧
      (0 < H.g (H.coverPoint x0 (L a)) k (H.tailSpatial t (R • a.val) a.val) →
        H.g (H.coverPoint x0 (L a)) k W < 0) := by
  obtain ⟨c,hc,hr⟩ := sphereLift_jet2 h.far t L hL he a v hv
  refine ⟨_,c,hc,hr,?_⟩
  rw [he a] at hk hn hβ ⊢
  exact actual_radial_boundary_sign (H.actualSphereRadius_pos h.far) hvn
    (h.stationary_boundary_coefficient a t k hk hn hβ v)

namespace ActualFirstConnector
variable {hR : H.R < R} (E : H.ActualFirstConnector x0 hR)

theorem initial_variation (h : H.GoodSphere R) (L : H.NormalLeg x0 E.start y)
    (hy : H.coverReach x0 y E.finish) (v : SpaceModel)
    (hv : inner ℝ E.initial.val v = 0) (hvn : v ≠ 0) :
    ∃ W u, H.CoverJet2 x0 E.start (H.tailSpatial 0 (R • E.initial.val) v) W u ∧
      (∀ s, u s ∈ range E.first) ∧ 0 < H.g (H.coverPoint x0 E.start) L.k0 W := by
  have he (a : ActualEndUnitSphere) : H.coverPoint x0 (E.first a) = H.tailSweep (0,R • a.val) :=
    (congrArg Subtype.val (congrFun E.first_proj a)).trans
      ((H.actualSphereChart_val hR a).trans (H.flow.zero _).symm)
  have hk := L.k0_sq.trans (L.null_of_achronal (E.no_strict_link Relation.ReflTransGen.refl hy))
  have hn (w : SpaceModel) (hw : inner ℝ E.initial.val w = 0) :
      H.g (H.coverPoint x0 E.start) L.k0 (H.tailSpatial 0 (R • E.initial.val) w) = 0 :=
    (congrArg (H.g (H.coverPoint x0 E.start) L.k0) (H.tailSpatial_zero _ w)).trans
      (E.start_normal L hy w hw)
  have hb := E.initial_radial_neg L hy h.closed (h.floor E.initial)
  obtain ⟨W,u,hj,hs,hh,_⟩ := h.lifted_boundary 0 E.first E.first_cont he E.initial L.k0
    hk hn hb.ne v hv hvn
  exact ⟨W,u,hj,hs,hh hb⟩

theorem final_variation (h : H.GoodSphere R) (L : H.NormalLeg x0 x E.finish)
    (hx : H.coverReach x0 E.start x) (v : SpaceModel)
    (hv : inner ℝ E.final.val v = 0) (hvn : v ≠ 0) :
    ∃ W u, H.CoverJet2 x0 E.finish (H.tailSpatial E.time (R • E.final.val) v) W u ∧
      (∀ s, u s ∈ range (H.actualCoverOrbitEval x0 E.time ∘ E.last)) ∧
      H.g (H.coverPoint x0 E.finish) L.k1 W < 0 := by
  let Z := H.actualCoverOrbitEval x0 E.time ∘ E.last
  have hz : Continuous Z := (H.actualCoverOrbitEval_continuous x0).comp
    (continuous_const.prodMk E.last_cont)
  have he (a : ActualEndUnitSphere) : H.coverPoint x0 (Z a) = H.tailSweep (E.time,R • a.val) :=
    congrArg (H.flow.eval E.time)
      ((congrArg Subtype.val (congrFun E.last_proj a)).trans (H.actualSphereChart_val hR a))
  have hk := L.k1_sq.trans (L.null_of_achronal (E.no_strict_link hx Relation.ReflTransGen.refl))
  have hb := E.final_radial_pos L hx h.closed (h.floor E.final)
  obtain ⟨W,u,hj,hs,_,hh⟩ := h.lifted_boundary E.time Z hz he E.final L.k1
    hk (E.end_normal L hx) hb.ne' v hv hvn
  exact ⟨W,u,hj,hs,hh hb⟩

end ActualFirstConnector

end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.PhysicalJet2.congr
#print axioms EMClassification.ClassificationInput.physicalJet2_exists
#print axioms EMClassification.ClassificationInput.NormalStation.lift_second
#print axioms EMClassification.ClassificationInput.coverJet2_exists
#print axioms EMClassification.ClassificationInput.sphereLift_jet2
#print axioms EMClassification.ClassificationInput.GoodSphere.lifted_boundary
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.initial_variation
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.final_variation
