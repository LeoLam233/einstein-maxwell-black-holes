import RAY_ACTUAL_SHORTER_SHOT
import RAY_ACTUAL_COLLISION_ANCHOR_R3

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section
namespace ActualSphereRay

variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {x y : actualPathClassCover x₀} {R : ℝ} {hR : H.R < R}
  {E F : H.ActualSphereRay x₀ hR} {s t : ℝ} {k l : SpaceTimeModel} {f g : PhaseMap M}

theorem Shot.shorter_shot_at (h : E.Shot x s k f) (hs : H.GoodSphere R)
    (hx : H.coverReach x₀ E.start x) {a : ℝ} (ha : 0 < a) (has : a ≤ s)
    {w : SpaceTimeModel} (hflight : H.Flight a (H.coverPoint x₀ y,w)
      (H.coverPoint x₀ E.finish,E.endTangent)) :
    ∃ Q : H.ActualSphereRay x₀ hR, Q.final = E.final ∧ Q.time = E.time ∧
      Q.start = y ∧ ∃ l g, Q.Shot y a l g := by
  obtain ⟨Q,hlabel,htime,l,g,hQ⟩ := h.shorter_shot hs hx ha has
  have hfin : Q.finish = E.finish := by
    apply H.cover_injective x₀
    rw [Q.finish_proj,E.finish_proj,hlabel,htime]
  have hend : Q.endTangent = E.endTangent := by
    change H.sphereVel Q.time R Q.final = H.sphereVel E.time R E.final
    rw [hlabel,htime]
  have hfl := hQ.flight
  rw [hfin,hend] at hfl
  have hn : Q.start = y :=
    H.cover_injective x₀ (Subtype.ext (congrArg Prod.fst (hfl.left hflight)))
  rw [hn] at hQ
  exact ⟨Q,hlabel,htime,hn,l,g,hQ⟩

theorem normalChain_reach_back (h : H.normalChain x₀ x y) : H.coverReach x₀ x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact ih.trans e.some.link

theorem Shot.open_intersection (hE : E.Shot E.start s k f) (hF : F.Shot F.start t l g)
    (hs : H.GoodSphere R) (htime : F.time = E.time)
    {a b : ℝ} (ha : 0 < a) (has : a < s) (hb : 0 < b) (hbt : b ≤ t)
    {p : M} {u v : SpaceTimeModel}
    (hEA : H.Flight a (p,u) (H.coverPoint x₀ E.finish,E.endTangent))
    (hFB : H.Flight b (p,v) (H.coverPoint x₀ F.finish,F.endTangent)) :
    E.final = F.final ∧ a = b := by
  obtain ⟨z,w,_,h₂,hReach,_,hDistinct,_⟩ := hE.split_lifted
    (t:=s-a) ⟨sub_nonneg.mpr has.le,sub_le_self _ ha.le⟩
  rw [sub_sub_cancel] at h₂
  have hpu : H.coverPoint x₀ z = p := congrArg Prod.fst (h₂.left hEA)
  have hFB' : H.Flight b (H.coverPoint x₀ z,v)
      (H.coverPoint x₀ F.finish,F.endTangent) := by rwa [hpu]
  obtain ⟨Q,hQL,hQT,hQz,k',f',hQ⟩ := hE.shorter_shot_at hs
    Relation.ReflTransGen.refl ha has.le h₂
  obtain ⟨P,hPL,hPT,hPz,l',g',hP⟩ := hF.shorter_shot_at hs
    Relation.ReflTransGen.refl hb hbt hFB'
  have hc := H.normalChain_reach x₀ hReach
  cases hc with
  | refl =>
    exact False.elim (hDistinct (sub_pos.mpr has) rfl)
  | tail hpre hleg =>
    have hpre' := normalChain_reach_back hpre
    have hQreach : H.coverReach x₀ Q.start z := by
      rw [hQz]
      exact Relation.ReflTransGen.refl
    have hPreach : H.coverReach x₀ P.start z := by
      rw [hPz]
      exact Relation.ReflTransGen.refl
    have heq := same_terminal_label_duration hQ hP hleg.some hpre' hQreach hPreach
      hQT (hPT.trans htime) hs.closed
    simpa only [hQL,hPL] using heq

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.shorter_shot_at
#print axioms EMClassification.ClassificationInput.ActualSphereRay.normalChain_reach_back
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.open_intersection
