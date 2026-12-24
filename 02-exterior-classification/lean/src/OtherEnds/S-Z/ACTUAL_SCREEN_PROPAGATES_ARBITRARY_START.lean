import DOC_ACTUAL_SIMPLY_CONNECTED_R2
open Set Function Filter
open scoped Manifold Topology
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}

def otherEndScreenIncoming (A : Set (actualPathClassCover x₀))
    (c : ℝ → actualPathClassCover x₀) : Prop :=
  ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ a ∈ A, a = c e ∨ H.coverStrict x₀ a (c e)

theorem otherEndScreenIncoming.follow
    {A : Set (actualPathClassCover x₀)} {c d : ℝ → actualPathClassCover x₀}
    (hc : otherEndScreenIncoming (H:=H) A c)
    (he : ∀ᶠ e in 𝓝[>] (0:ℝ), H.coverStrict x₀ (c e) (d e)) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ a ∈ A, H.coverStrict x₀ a (d e) := by
  filter_upwards [hc,he] with e hce hde
  obtain ⟨a,ha,heq|hstrict⟩ := hce
  · exact ⟨a,ha,heq.symm ▸ hde⟩
  · exact ⟨a,ha,Relation.TransGen.trans hstrict hde⟩

theorem otherEndScreenIncoming.extend
    {A : Set (actualPathClassCover x₀)} {c d : ℝ → actualPathClassCover x₀}
    (hc : otherEndScreenIncoming (H:=H) A c)
    (he : ∀ᶠ e in 𝓝[>] (0:ℝ), H.coverStrict x₀ (c e) (d e)) :
    otherEndScreenIncoming (H:=H) A d :=
  (hc.follow he).mono fun _ h => by
    obtain ⟨a,ha,h⟩ := h
    exact ⟨a,ha,Or.inr h⟩

def otherEndScreenArrival (A : Set (actualPathClassCover x₀))
    (x : actualPathClassCover x₀) (k : SpaceTimeModel) : Prop :=
  ∃ X Y W Z c d, LightScreen (H.g (H.coverPoint x₀ x)) k X Y ∧
    H.CoverJet2 x₀ x X W c ∧ H.CoverJet2 x₀ x Y Z d ∧
    otherEndScreenIncoming (H:=H) A c ∧ otherEndScreenIncoming (H:=H) A d ∧
    0 < H.g (H.coverPoint x₀ x) k W + H.g (H.coverPoint x₀ x) k Z

/-- The actual second-order screen variation advances down one null
leg with nonnegative index gain. No crossed cover sheet or global
sphere minimality enters until the terminal comparison. -/
theorem other_end_same_screen_arrival_propagates_on_true_null_leg
    (A : Set (actualPathClassCover x₀)) {x y : actualPathClassCover x₀}
    (L : H.NormalLeg x₀ x y) (hn : L.world = 0)
    (h : otherEndScreenArrival (H:=H) A x L.k0) :
    otherEndScreenArrival (H:=H) A y L.k1 := by
  obtain ⟨X,Y,W,Z,c,d,hs,hc,hd,h₁,h₂,hp⟩ := h
  obtain ⟨U,V,hu,hv,hU,hV,hS,hT⟩ := L.transport_screen hs
  obtain ⟨hu',hv',hg⟩ := NormalLeg.shifted_trials hn hU hV hu hv hS 0 0
  let k : SpaceTimeModel := L.k1
  have hshift (a : SpaceTimeModel) : a + (0:ℝ) • k = a := by rw [zero_smul,add_zero]
  rw [hshift] at hu' hv'
  let α := H.g (H.coverPoint x₀ x) L.k0 W + L.gain (L.shift U 0)
  let β := H.g (H.coverPoint x₀ x) L.k0 Z + L.gain (L.shift V 0)
  have hpos : 0 < α + β := by unfold α β; linarith only [hp,hg]
  obtain ⟨W',c',hc',ha⟩ := ActualFirstConnector.prescribe_pairing L (L.dstRead (U 1)) (α - (α+β)/4)
  obtain ⟨Z',d',hd',hb⟩ := ActualFirstConnector.prescribe_pairing L (L.dstRead (V 1)) (β - (α+β)/4)
  have ha' : H.g (H.coverPoint x₀ y) L.k1 W' < α := ha.trans_lt (sub_lt_self _ (div_pos hpos (by norm_num)))
  have hb' : H.g (H.coverPoint x₀ y) L.k1 Z' < β := hb.trans_lt (sub_lt_self _ (div_pos hpos (by norm_num)))
  refine ⟨_,_,W',Z',c',d',hT,hc',hd',h₁.extend (hu'.shortcut hn hc hc' ha'),
    h₂.extend (hv'.shortcut hn hd hd' hb'),?_⟩
  rw [ha,hb]
  linarith only [hpos]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_same_screen_arrival_propagates_on_true_null_leg

