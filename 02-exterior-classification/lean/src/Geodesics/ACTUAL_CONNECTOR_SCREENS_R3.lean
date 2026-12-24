import GEODESIC_ACTUAL_CONNECTOR_SECOND_JETS
import GEODESIC_ACTUAL_SPHERE_SCREEN_R2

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
    {x y : actualPathClassCover x0} {R : ℝ} {hR : H.R < R}

theorem GoodSphere.translated_frame (h : H.GoodSphere R) (a : ActualEndUnitSphere)
    (t : ℝ) (p : M) (hp : p = H.tailSweep (t,R • a.val)) :
    ActualSpacelikeFrame (H.g p) (H.tailSpatial t (R • a.val))
      (H.framePush t (H.selectedEnd.ι (R • a.val)) (H.selectedEnd.normal (R • a.val))) := by
  subst p
  have hx := h.far.trans_eq (H.actualSphereRadius_eq h.far a).symm
  have hf := H.endFrame hx (h.floor a)
  refine ⟨actualMetric_symmetry H.g H.lorentz _,(H.framePush_pair t _ _ _).trans hf.unit,
    ?_,h.floor a t⟩
  intro v
  let N := H.framePush t (H.selectedEnd.ι (R • a.val)) (H.selectedEnd.normal (R • a.val))
  have he : H.tailSpatial t (R • a.val) v = H.framePush t (H.selectedEnd.ι (R • a.val))
      (H.endJ (R • a.val) v) := H.framePush_spatial t hx v
  exact (congrArg (fun w : SpaceTimeModel => H.g (H.tailSweep (t,R • a.val)) N w) he).trans
    ((H.framePush_pair t _ _ _).trans (hf.normal v))

namespace ActualFirstConnector

variable (E : H.ActualFirstConnector x0 hR)

/-- Honest trial endpoint curves; both start on the chosen lift. -/
theorem initial_screen (h : H.GoodSphere R) (L : H.NormalLeg x0 E.start y)
    (hy : H.coverReach x0 y E.finish) :
    ∃ X Y W Z u v, LightScreen (H.g (H.coverPoint x0 E.start)) L.k0 X Y ∧
      H.CoverJet2 x0 E.start X W u ∧ H.CoverJet2 x0 E.start Y Z v ∧
      (∀ s, u s ∈ range E.first) ∧ (∀ s, v s ∈ range E.first) ∧
      0 < H.g (H.coverPoint x0 E.start) L.k0 W + H.g (H.coverPoint x0 E.start) L.k0 Z := by
  have he : H.coverPoint x0 E.start = H.tailSweep (0,R • E.initial.val) :=
    (congrArg Subtype.val (congrFun E.first_proj E.initial)).trans
      ((H.actualSphereChart_val hR E.initial).trans (H.flow.zero _).symm)
  have hn (w : SpaceModel) (hw : inner ℝ E.initial.val w = 0) :
      H.g (H.coverPoint x0 E.start) L.k0 (H.tailSpatial 0 (R • E.initial.val) w) = 0 :=
    (congrArg (H.g (H.coverPoint x0 E.start) L.k0) (H.tailSpatial_zero _ w)).trans
      (E.start_normal L hy w hw)
  obtain ⟨a,b,ha,hb,ha',hb',hs⟩ := (h.translated_frame E.initial 0 _ he).screen E.initial L.k0 hn
  obtain ⟨W,u,hu,hr,hW⟩ := E.initial_variation h L hy a ha' ha
  obtain ⟨Z,v,hv,hr',hZ⟩ := E.initial_variation h L hy b hb' hb
  exact ⟨_,_,W,Z,u,v,hs,hu,hv,hr,hr',add_pos hW hZ⟩

/-- Modulo the actual final velocity the transported unit vector
is tangent to the final lift, with a strict final acceleration sign. -/
theorem final_representative (h : H.GoodSphere R) (L : H.NormalLeg x0 x E.finish)
    (hx : H.coverReach x0 E.start x) (X : SpaceTimeModel)
    (hp : H.g (H.coverPoint x0 E.finish) L.k1 X = 0)
    (hn : H.g (H.coverPoint x0 E.finish) X X = 1) :
    ∃ r : ℝ, ∃ W u, H.CoverJet2 x0 E.finish (X + r • (show SpaceTimeModel from L.k1)) W u ∧
      (∀ s, u s ∈ range (H.actualCoverOrbitEval x0 E.time ∘ E.last)) ∧
      H.g (H.coverPoint x0 E.finish) L.k1 W < 0 := by
  have he : H.coverPoint x0 E.finish = H.tailSweep (E.time,R • E.final.val) :=
    congrArg (H.flow.eval E.time)
      ((congrArg Subtype.val (congrFun E.last_proj E.final)).trans (H.actualSphereChart_val hR E.final))
  have hk := L.k1_sq.trans (L.null_of_achronal (E.no_strict_link hx Relation.ReflTransGen.refl))
  have hb := E.final_radial_pos L hx h.closed (h.floor E.final)
  obtain ⟨r,w,hw,ha,heq⟩ := (h.translated_frame E.final E.time _ he).meet E.final L.k1 X
    hk (E.end_normal L hx) hb.ne' hp hn
  obtain ⟨W,u,hj,hr,hw'⟩ := E.final_variation h L hx w ha hw
  refine ⟨r,W,u,?_,hr,hw'⟩
  rw [heq]
  exact hj

end ActualFirstConnector
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.GoodSphere.translated_frame
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.initial_screen
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.final_representative
