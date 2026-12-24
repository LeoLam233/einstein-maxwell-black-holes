import GEODESIC_ACTUAL_CONNECTOR_SCREENS_R3
import GEODESIC_ACTUAL_TRIAL_GAIN_R2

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
namespace ActualFirstConnector

variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0} {R : ℝ} {hR : H.R < R} (E : H.ActualFirstConnector x0 hR)


def Incoming (c : ℝ → actualPathClassCover x0) : Prop :=
  ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ a : ActualEndUnitSphere,
    E.first a = c e ∨ H.coverStrict x0 (E.first a) (c e)

theorem incoming_start {c : ℝ → actualPathClassCover x0}
    (hc : ∀ e, c e ∈ range E.first) : E.Incoming c := by
  apply Eventually.of_forall
  intro e
  obtain ⟨a,ha⟩ := hc e
  exact ⟨a,Or.inl ha⟩

variable {E} {c d : ℝ → actualPathClassCover x0}

theorem Incoming.follow (h : E.Incoming c)
    (he : ∀ᶠ e in 𝓝[>] (0:ℝ), H.coverStrict x0 (c e) (d e)) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ a, H.coverStrict x0 (E.first a) (d e) := by
  filter_upwards [h,he] with e hc hd
  obtain ⟨a,ha|ha⟩ := hc
  · exact ⟨a,ha.symm ▸ hd⟩
  · exact ⟨a,Relation.TransGen.trans ha hd⟩

theorem Incoming.extend (h : E.Incoming c)
    (he : ∀ᶠ e in 𝓝[>] (0:ℝ), H.coverStrict x0 (c e) (d e)) : E.Incoming d :=
  (h.follow he).mono fun _ h' => h'.imp (fun _ he' => Or.inr he')

theorem Incoming.no_exit (h : E.Incoming c)
    (hd : ∀ e, d e ∈ range (H.actualCoverOrbitEval x0 E.time ∘ E.last))
    (he : ∀ᶠ e in 𝓝[>] (0:ℝ), H.coverStrict x0 (c e) (d e)) : False := by
  obtain ⟨e,a,ha⟩ := (h.follow he).exists
  obtain ⟨b,hb⟩ := hd e
  rw [← hb] at ha
  exact E.achronal a b ha

variable (E)

def ScreenArrival (x : actualPathClassCover x0) (k : SpaceTimeModel) : Prop :=
  ∃ X Y W Z c d, LightScreen (H.g (H.coverPoint x0 x)) k X Y ∧
    H.CoverJet2 x0 x X W c ∧ H.CoverJet2 x0 x Y Z d ∧ E.Incoming c ∧ E.Incoming d ∧
    0 < H.g (H.coverPoint x0 x) k W + H.g (H.coverPoint x0 x) k Z

theorem start_arrival (h : H.GoodSphere R) (L : H.NormalLeg x0 E.start y)
    (hy : H.coverReach x0 y E.finish) : E.ScreenArrival E.start L.k0 := by
  obtain ⟨X,Y,W,Z,c,d,hs,hc,hd,h₁,h₂,hp⟩ := E.initial_screen h L hy
  exact ⟨X,Y,W,Z,c,d,hs,hc,hd,E.incoming_start h₁,E.incoming_start h₂,hp⟩

theorem scale_arrival {k k' : SpaceTimeModel} (h : E.ScreenArrival x k)
    {r : ℝ} (hr : 0 < r) (he : k' = r • k) : E.ScreenArrival x k' := by
  subst k'
  obtain ⟨X,Y,W,Z,c,d,hs,hc,hd,h₁,h₂,hp⟩ := h
  refine ⟨X,Y,W,Z,c,d,hs.rescale r,hc,hd,h₁,h₂,?_⟩
  let B : ChartBilinear := H.g (H.coverPoint x0 x)
  change 0 < B (r • k) W + B (r • k) Z
  rw [map_smul,smul_apply,smul_apply,← smul_add,smul_eq_mul]
  exact mul_pos hr hp

theorem prescribe_pairing (L : H.NormalLeg x0 x y) (X : SpaceTimeModel) (b : ℝ) :
    ∃ W c, H.CoverJet2 x0 y X W c ∧ H.g (H.coverPoint x0 y) L.k1 W = b := by
  let T : SpaceTimeModel := H.timeDirection (H.coverPoint x0 y)
  let B : ChartBilinear := H.g (H.coverPoint x0 y)
  let k : SpaceTimeModel := L.k1
  have ht : B k T ≠ 0 := L.k1_causal.2.ne
  let W := (b / B k T) • T
  obtain ⟨c,hc⟩ := H.coverJet2_exists x0 y X W
  refine ⟨W,c,hc,?_⟩
  change B k ((b/B k T) • T) = b
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ht]

end ActualFirstConnector
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.incoming_start
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.Incoming.follow
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.Incoming.extend
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.Incoming.no_exit
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.start_arrival
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.scale_arrival
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.prescribe_pairing
