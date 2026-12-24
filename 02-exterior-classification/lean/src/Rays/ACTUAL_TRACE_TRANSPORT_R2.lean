import RAY_ACTUAL_JACOBI_INDEX_R3
import RAY_ACTUAL_INDEX_CEILING_R2

namespace EMClassification
theorem jacobiEnd_smul (B : ChartBilinear) (X J P : SpaceTimeModel) (r : ℝ) :
    jacobiEnd B X J (r • P) = r * jacobiEnd B X J P := by
  simp only [jacobiEnd,map_smul,smul_apply,smul_eq_mul]
  ring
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
namespace ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} (E : H.ActualSphereRay x0 hR)

def BaseTrace (x : actualPathClassCover x0) (k J P K Q : SpaceTimeModel) : Prop :=
  let B : ChartBilinear := H.g (H.coverPoint x0 x)
  ∀ X Y, LightScreen B k X Y → ∃ (r s a b : ℝ), a + b < 0 ∧
    E.Shield x k ((X+r•k)-J) (a + jacobiEnd B (X+r•k) J P) ∧
    E.Shield x k ((Y+s•k)-K) (b + jacobiEnd B (Y+s•k) K Q)

def UpperTrace (x : actualPathClassCover x0) (k J P K Q : SpaceTimeModel) : Prop :=
  let B : ChartBilinear := H.g (H.coverPoint x0 x)
  ∀ X Y, LightScreen B k X Y → ∃ a b : ℝ, a + b < 0 ∧
    E.Ceiling x k (X-J) (a + jacobiEnd B X J P) ∧
    E.Ceiling x k (Y-K) (b + jacobiEnd B Y K Q)

variable {E} {J P K Q k : SpaceTimeModel}

theorem UpperTrace.asBase (h : E.UpperTrace x k J P K Q) :
    E.BaseTrace x k J P K Q := by
  intro X Y hs
  obtain ⟨a,b,ha,hb,hc⟩ := h X Y hs
  refine ⟨0,0,a,b,ha,?_⟩
  rw [zero_smul,add_zero,add_zero]
  exact ⟨Or.inl hb,Or.inl hc⟩

theorem UpperTrace.scale (h : E.UpperTrace x k J P K Q) {r : ℝ} (hr : 0 < r) :
    E.UpperTrace x (r•k) J (r•P) K (r•Q) := by
  intro X Y hs
  have hs' := hs.rescale r⁻¹
  rw [inv_smul_smul₀ hr.ne'] at hs'
  obtain ⟨a,b,hab,ha,hb⟩ := h X Y hs'
  refine ⟨r*a,r*b,?_,?_,?_⟩
  · rw [← mul_add]
    exact mul_neg_of_pos_of_neg hr hab
  · rw [jacobiEnd_smul (H.g (H.coverPoint x0 x)) X J P r,← mul_add]
    exact ha.rescale hr
  · rw [jacobiEnd_smul (H.g (H.coverPoint x0 x)) Y K Q r,← mul_add]
    exact hb.rescale hr

theorem start_trace (h : E.UpperTrace E.start k J P K Q)
    (hs : LightScreen (H.g (H.coverPoint x0 E.start)) k J K) :
    0 < H.g (H.coverPoint x0 E.start) P J + H.g (H.coverPoint x0 E.start) Q K := by
  obtain ⟨a,b,hab,ha,hb⟩ := h J K hs
  rw [sub_self] at ha hb
  have hi : E.Incoming (fun _ => E.start) := Eventually.of_forall fun _ => Or.inl rfl
  have h₁ := ha _ _ (fixed E.start) hi
  have h₂ := hb _ _ (fixed E.start) hi
  have hk (B : ChartBilinear) (k J P K Q : SpaceTimeModel)
      (h₁ : B k 0 ≤ a + jacobiEnd B J J P) (h₂ : B k 0 ≤ b + jacobiEnd B K K Q) :
      0 < B P J + B Q K := by
    simp only [map_zero,jacobiEnd] at h₁ h₂
    linarith only [hab,h₁,h₂]
  exact hk (H.g (H.coverPoint x0 E.start)) k J P K Q h₁ h₂

variable {L : H.NormalLeg x0 x y} {J' P' K' Q' : SpaceTimeModel} {j d l f : ℝ → SpaceTimeModel}

theorem BaseTrace.step (h : E.BaseTrace y L.k1 J' P' K' Q')
    (hn : L.world = 0)
    (hj : L.Jacobi J J' P P' j d) (hl : L.Jacobi K K' Q Q' l f) :
    E.UpperTrace x L.k0 J P K Q := by
  intro X Y hs
  obtain ⟨U,V,hu,hv,hU,hV,hS,hT⟩ := L.transport_screen hs
  obtain ⟨r,s,a,b,hab,ha,hb⟩ := h _ _ hT
  obtain ⟨hu',hv',hg⟩ := NormalLeg.shifted_trials hn hU hV hu hv hS r s
  have hA := ha.pull (hu'.asTest.sub hj.test) hn
  have hB := hb.pull (hv'.asTest.sub hl.test) hn
  rw [hj.net_eq hu' hn,show ∀ u v w z : ℝ, u + v - (w + v - z) = (u-w)+z
    from fun _ _ _ _ => by ring] at hA
  rw [hl.net_eq hv' hn,show ∀ u v w z : ℝ, u + v - (w + v - z) = (u-w)+z
    from fun _ _ _ _ => by ring] at hB
  refine ⟨a - L.gain (L.shift U r),b - L.gain (L.shift V s),?_,hA,hB⟩
  linarith only [hab,hg]

end ActualSphereRay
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
namespace ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} (E : H.ActualSphereRay x0 hR)

abbrev spatial : SpaceModel →L[ℝ] SpaceTimeModel := H.tailSpatial E.time (R • E.final.val)
abbrev endMetric : ChartBilinear := H.g (H.coverPoint x0 E.finish)
def endAcc (v : SpaceModel) : SpaceTimeModel :=
  H.framePush E.time (H.selectedEnd.ι (R • E.final.val)) (H.endSphereAcc R E.final v)

def EndShape (k J P : SpaceTimeModel) : Prop :=
  ∃ v : SpaceModel, inner ℝ E.final.val v = 0 ∧ J = E.spatial v ∧
  ∀ w, inner ℝ E.final.val w = 0 →
    E.endMetric k (E.endAcc (w-v)) = E.endMetric k (E.endAcc w) + jacobiEnd E.endMetric (E.spatial w) J P

theorem end_read (a : ActualEndUnitSphere) :
    H.coverPoint x0 (H.actualCoverOrbitEval x0 E.time (E.last a)) = H.tailSweep (E.time,R • a.val) :=
  congrArg (H.flow.eval E.time)
    ((congrArg Subtype.val (congrFun E.last_proj a)).trans (H.actualSphereChart_val hR a))

theorem end_jet (v : SpaceModel) (hv : inner ℝ E.final.val v = 0) :
    ∃ c, H.CoverJet2 x0 E.finish (E.spatial v) (E.endAcc v) c ∧
      ∀ s, c s ∈ range (H.actualCoverOrbitEval x0 E.time ∘ E.last) :=
  sphereLift_jet2 hR E.time _ ((H.actualCoverOrbitEval_continuous x0).comp
    (continuous_const.prodMk E.last_cont)) E.end_read E.final v hv

theorem end_negative (h : H.GoodSphere R)
    (L : H.NormalLeg x0 x E.finish) (hx : H.coverReach x0 E.start x)
    (v : SpaceModel) (hv : v ≠ 0) : E.endMetric L.k1 (E.endAcc v) < 0 := by
  have hk := L.k1_sq.trans (L.null_of_achronal (E.no_strict_link hx Relation.ReflTransGen.refl))
  have hn := E.end_normal L hx
  have hb := E.final_radial_pos L hx h.closed (h.floor E.final)
  let k : SpaceTimeModel := L.k1
  have hp : H.coverPoint x0 E.finish = H.tailSweep (E.time,R • E.final.val) := E.end_read E.final
  change H.g (H.coverPoint x0 E.finish) k (E.endAcc v) < 0
  rw [hp] at hk hn hb ⊢
  exact (actual_radial_boundary_sign (H.actualSphereRadius_pos h.far) hv
    (h.stationary_boundary_coefficient E.final E.time k hk hn hb.ne' v)).2 hb

theorem end_shield (h : H.GoodSphere R)
    (L : H.NormalLeg x0 x E.finish) (hx : H.coverReach x0 E.start x)
    {J P : SpaceTimeModel} (hj : E.EndShape L.k1 J P) (X : SpaceTimeModel)
    (hp : E.endMetric L.k1 X = 0) (hu : E.endMetric X X = 1) :
    let k : SpaceTimeModel := L.k1
    ∃ r a : ℝ, a < 0 ∧ E.Shield E.finish k ((X+r•k)-J)
      (a + jacobiEnd E.endMetric (X+r•k) J P) := by
  dsimp only
  have he : H.coverPoint x0 E.finish = H.tailSweep (E.time,R • E.final.val) := E.end_read E.final
  have hk := L.k1_sq.trans (L.null_of_achronal (E.no_strict_link hx Relation.ReflTransGen.refl))
  have hb := E.final_radial_pos L hx h.closed (h.floor E.final)
  obtain ⟨r,w,hw,ha,heq⟩ := (h.translated_frame E.final E.time _ he).meet E.final L.k1 X
    hk (E.end_normal L hx) hb.ne' hp hu
  obtain ⟨v,hv,rfl,hr⟩ := hj
  have ht : inner ℝ E.final.val (w-v) = 0 := by rw [inner_sub_right,ha,hv,sub_zero]
  obtain ⟨c,hc,hs⟩ := E.end_jet (w-v) ht
  refine ⟨r,_,E.end_negative h L hx w hw,Or.inr ⟨E.endAcc (w-v),c,?_,hs,?_⟩⟩
  · rw [heq]
    rw [map_sub] at hc
    exact hc
  · rw [heq]
    exact (hr _ ha).le

theorem sphere_base (h : H.GoodSphere R)
    (L : H.NormalLeg x0 x E.finish) (hx : H.coverReach x0 E.start x)
    {J P K Q : SpaceTimeModel} (hj : E.EndShape L.k1 J P) (hl : E.EndShape L.k1 K Q) :
    E.BaseTrace E.finish L.k1 J P K Q := by
  intro X Y hs
  obtain ⟨r,a,ha,hx'⟩ := E.end_shield h L hx hj X hs.kX hs.XX
  obtain ⟨s,b,hb,hy'⟩ := E.end_shield h L hx hl Y hs.kY hs.YY
  exact ⟨r,s,a,b,add_neg ha hb,hx',hy'⟩

end ActualSphereRay
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.jacobiEnd_smul
#print axioms EMClassification.ClassificationInput.ActualSphereRay.UpperTrace.asBase
#print axioms EMClassification.ClassificationInput.ActualSphereRay.UpperTrace.scale
#print axioms EMClassification.ClassificationInput.ActualSphereRay.start_trace
#print axioms EMClassification.ClassificationInput.ActualSphereRay.BaseTrace.step
#print axioms EMClassification.ClassificationInput.ActualSphereRay.end_read
#print axioms EMClassification.ClassificationInput.ActualSphereRay.end_jet
#print axioms EMClassification.ClassificationInput.ActualSphereRay.end_negative
#print axioms EMClassification.ClassificationInput.ActualSphereRay.end_shield
#print axioms EMClassification.ClassificationInput.ActualSphereRay.sphere_base
