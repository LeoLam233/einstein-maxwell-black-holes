import RAY_ACTUAL_INTERIOR
import RAY_ACTUAL_GENERAL_SHORTCUT_R2
import GEODESIC_ACTUAL_SCREEN_ARRIVAL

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


theorem fixed (x : actualPathClassCover x0) :
    H.CoverJet2 x0 x 0 0 (fun _ => x) := by
  refine ⟨rfl,continuousAt_const,⟨rfl,continuousAt_const,?_⟩⟩
  intro q _
  have hz : chartForward q (H.coverPoint x0 x) (0:SpaceTimeModel) = 0 :=
    map_zero (chartForward q (H.coverPoint x0 x))
  refine ⟨0,?_,?_⟩
  · rw [hz]
    change ActualJet2 (fun _ => extChartAt STModel q (H.coverPoint x0 x)) 0 0 0
    refine ⟨hasDerivAt_const _ _,Eventually.of_forall fun _ => differentiableAt_const _,?_⟩
    simp only [deriv_const']
    exact hasDerivAt_const _ _
  · rw [hz,jetAcceleration,geodesicField_zero]
    exact sub_zero _

def Incoming (c : ℝ → actualPathClassCover x0) :=
  ∀ᶠ e in 𝓝[>] (0:ℝ), E.start = c e ∨ H.coverStrict x0 E.start (c e)

def Ceiling (x : actualPathClassCover x0) (k V : SpaceTimeModel) (a : ℝ) :=
  ∀ W c, H.CoverJet2 x0 x V W c → E.Incoming c → H.g (H.coverPoint x0 x) k W ≤ a

def Shield (x : actualPathClassCover x0) (k V : SpaceTimeModel) (a : ℝ) :=
  E.Ceiling x k V a ∨
  ∃ W c, H.CoverJet2 x0 x V W c ∧ (∀ e, c e ∈ range (H.actualCoverOrbitEval x0 E.time ∘ E.last)) ∧
    H.g (H.coverPoint x0 x) k W ≤ a

variable {E} {c d : ℝ → actualPathClassCover x0} {k V : SpaceTimeModel} {a : ℝ}

theorem Incoming.advance (h : E.Incoming c)
    (he : ∀ᶠ e in 𝓝[>] (0:ℝ), H.coverStrict x0 (c e) (d e)) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), H.coverStrict x0 E.start (d e) := by
  filter_upwards [h,he] with e hc hd
  rcases hc with ha|ha
  · exact ha.symm ▸ hd
  exact Relation.TransGen.trans ha hd

theorem Ceiling.rescale (h : E.Ceiling x k V a) {r : ℝ} (hr : 0 < r) :
    E.Ceiling x (r • k) V (r*a) := by
  intro W c hc hi
  let B : ChartBilinear := H.g (H.coverPoint x0 x)
  change B (r • k) W ≤ r*a
  rw [map_smul,smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h W c hc hi) hr.le

theorem Shield.pull {L : H.NormalLeg x0 x y} {X Y : SpaceTimeModel} {u : ℝ → SpaceTimeModel}
    (h : E.Shield y L.k1 Y a) (hU : L.ScreenTest X Y u) (hn : L.world = 0) :
    E.Ceiling x L.k0 X (a - L.net u) := by
  intro W c hc hi
  apply le_of_not_gt
  intro hlt
  have hpos : a < H.g (H.coverPoint x0 x) L.k0 W + L.net u := sub_lt_iff_lt_add.mp hlt
  rcases h with h|⟨Z,d,hd,hr,hz⟩
  · obtain ⟨b,hb,hb'⟩ := exists_between hpos
    obtain ⟨Z,d,hd,hz⟩ := ActualFirstConnector.prescribe_pairing L Y b
    have he := hi.advance (hU.shortcut hn hc hd (hz.trans_lt hb'))
    exact hb.not_ge (hz ▸ h Z d hd (he.mono fun _ he' => Or.inr he'))
  obtain ⟨e,he⟩ := (hi.advance (hU.shortcut hn hc hd (hz.trans_lt hpos))).exists
  obtain ⟨v,hv⟩ := hr e
  rw [← hv] at he
  exact E.achronal v he

end ActualSphereRay
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.fixed
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Incoming.advance
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Ceiling.rescale
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shield.pull
