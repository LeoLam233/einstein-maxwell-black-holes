import RAY_ACTUAL_NORMAL_START_R3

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
namespace ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} (E : H.ActualSphereRay x0 hR)

abbrev PhaseMap (M : Type*) := SpaceModel → M × SpaceTimeModel

def prev {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y) (r : ℝ) (f : PhaseMap M) :
    PhaseMap M :=
  phaseScale r⁻¹ ∘ L.retreat ∘ phaseScale r ∘ f

/-- A finite solution chart along one true ray. The time spent on each
leg is its affine length after the prescribed terminal normalization. -/
inductive Shot : actualPathClassCover x0 → ℝ → SpaceTimeModel → PhaseMap M → Prop
  | last {x : actualPathClassCover x0} (L : H.NormalLeg x0 x E.finish) {r : ℝ}
      (hr : 0 < r) (he : (show SpaceTimeModel from L.k1) = r • E.endTangent) :
      Shot x r (r⁻¹ • (show SpaceTimeModel from L.k0))
        (prev L r (H.sphereState E.time R))
  | cons {x y : actualPathClassCover x0} (L : H.NormalLeg x0 x y) {r s : ℝ}
      {k : SpaceTimeModel} {f : PhaseMap M} (rest : Shot y s k f)
      (hr : 0 < r) (he : (show SpaceTimeModel from L.k1) = r • k) :
      Shot x (s+r) (r⁻¹ • (show SpaceTimeModel from L.k0)) (prev L r f)

variable {E} {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

theorem Shot.pos (h : E.Shot x s k f) : 0 < s := by
  induction h with
  | last _ hr _ => exact hr
  | cons _ _ hr _ ih => exact add_pos ih hr

theorem Shot.reach (h : E.Shot x s k f) : H.coverReach x0 x E.finish := by
  induction h with
  | last L _ _ => exact L.link
  | cons L _ _ _ ih => exact Relation.ReflTransGen.trans L.link ih

theorem Shot.front (h : E.Shot x s k f) :
    ∃ y, ∃ K : H.NormalLeg x0 x y, H.coverReach x0 y E.finish ∧
      ∃ r : ℝ, 0 < r ∧ k = r • (show SpaceTimeModel from K.k0) := by
  cases h with
  | last L hr _ => exact ⟨_,L,Relation.ReflTransGen.refl,_,inv_pos.mpr hr,rfl⟩
  | cons L tail hr _ => exact ⟨_,L,tail.reach,_,inv_pos.mpr hr,rfl⟩

theorem Shot.val (h : E.Shot x s k f) : f E.final.val = (H.coverPoint x0 x,k) := by
  induction h with
  | @last x L r hr he =>
    have hq : phaseScale r (H.sphereState E.time R E.final.val) = L.dstPhase := by
      rw [E.end_state]; exact Prod.ext rfl he.symm
    rw [prev,comp_apply,comp_apply,comp_apply,hq,L.retreat_eq];rfl
  | @cons x y L r s k f tail hr he ih =>
    have hq : phaseScale r (f E.final.val) = L.dstPhase := by
      rw [ih]; exact Prod.ext rfl he.symm
    rw [prev,comp_apply,comp_apply,comp_apply,hq,L.retreat_eq];rfl

theorem can_shoot (E : H.ActualSphereRay x0 hR) (hs : H.GoodSphere R) :
    ∃ s k f, E.Shot E.start s k f := by
  have h : H.coverReach x0 E.start E.start → ∃ s k f, E.Shot E.start s k f := by
    refine Relation.TransGen.head_induction_on
      (motive:=fun x _ => H.coverReach x0 E.start x → ∃ s k f, E.Shot x s k f)
      E.light_chain ?_ ?_
    · rintro x ⟨L,_⟩ hx
      obtain ⟨r,hr,he⟩ := E.end_scale hs L hx
      exact ⟨_,_,_,Shot.last L hr he⟩
    rintro x y ⟨L,_⟩ _ ih hx
    obtain ⟨s,k,f,tail⟩ := ih (Relation.ReflTransGen.trans hx L.link)
    obtain ⟨z,K,hz,t,ht,he⟩ := tail.front
    obtain ⟨b,hb,hu⟩ := E.joint_matching L K hx hz
    have hh : k = (t*b) • (show SpaceTimeModel from L.k1) := by
      rw [he,hu]
      exact smul_smul t b (show SpaceTimeModel from L.k1)
    have hm : (show SpaceTimeModel from L.k1) = (t*b)⁻¹ • k := by
      rw [hh,inv_smul_smul₀ (mul_pos ht hb).ne']
    exact ⟨_,_,_,Shot.cons L tail (inv_pos.mpr (mul_pos ht hb)) hm⟩
  exact h Relation.ReflTransGen.refl

end ActualSphereRay
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.pos
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.reach
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.front
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.val
#print axioms EMClassification.ClassificationInput.ActualSphereRay.can_shoot
