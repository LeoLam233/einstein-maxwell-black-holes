import TOD6_OTHER_END_ACTUAL_SCREEN_PROPAGATES_ARBITRARY_START
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside}

/-- The proof-relevant information at an advanced screen endpoint:
the strict comparison from the original first sphere actually
visited the original swept cut. Later strict steps preserve that. -/
def otherEndScreenThrough (A P : Set (actualPathClassCover o))
    (c : ℝ → actualPathClassCover o) : Prop :=
  ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ a ∈ A, ∃ p ∈ P, H.coverStrict o a p ∧ H.coverStrict o p (c e)

theorem otherEndScreenThrough.extend
    {A P : Set (actualPathClassCover o)} {c d : ℝ → actualPathClassCover o}
    (h : otherEndScreenThrough (H:=H) A P c)
    (he : ∀ᶠ e in 𝓝[>] (0:ℝ), H.coverStrict o (c e) (d e)) :
    otherEndScreenThrough (H:=H) A P d := by
  filter_upwards [h,he] with e he₀ he₁
  obtain ⟨a,ha,p,hp,hap,hpc⟩ := he₀
  exact ⟨a,ha,p,hp,hap,Relation.TransGen.trans hpc he₁⟩

def otherEndScreenArrivalThrough (A P : Set (actualPathClassCover o))
    (x : actualPathClassCover o) (k : SpaceTimeModel) : Prop :=
  ∃ X Y W Z c d, LightScreen (H.g (H.coverPoint o x)) k X Y ∧
    H.CoverJet2 o x X W c ∧ H.CoverJet2 o x Y Z d ∧
    otherEndScreenThrough (H:=H) A P c ∧ otherEndScreenThrough (H:=H) A P d ∧
    0 < H.g (H.coverPoint o x) k W + H.g (H.coverPoint o x) k Z

/-- Preserve the actual patch visit while transporting the same
positive two-screen arrival across each subsequent native null leg. -/
theorem other_end_screen_arrival_through_patch_propagates_real_leg
    (A P : Set (actualPathClassCover o)) {x y : actualPathClassCover o}
    (L : H.NormalLeg o x y) (hN : L.world = 0)
    (h : otherEndScreenArrivalThrough (H:=H) A P x L.k0) :
    otherEndScreenArrivalThrough (H:=H) A P y L.k1 := by
  obtain ⟨X,Y,W,Z,c,d,hs,hc,hd,h₁,h₂,hp⟩ := h
  obtain ⟨U,V,hu,hv,hU,hV,hS,hT⟩ := L.transport_screen hs
  obtain ⟨hu',hv',hg⟩ := NormalLeg.shifted_trials hN hU hV hu hv hS 0 0
  let k : SpaceTimeModel := L.k1
  have hshift (a : SpaceTimeModel) : a + (0:ℝ) • k = a := by rw [zero_smul,add_zero]
  rw [hshift] at hu' hv'
  let α := H.g (H.coverPoint o x) L.k0 W + L.gain (L.shift U 0)
  let β := H.g (H.coverPoint o x) L.k0 Z + L.gain (L.shift V 0)
  have hpos : 0 < α + β := by unfold α β; linarith only [hp,hg]
  obtain ⟨W',c',hc',ha⟩ := ActualFirstConnector.prescribe_pairing L (L.dstRead (U 1)) (α-(α+β)/4)
  obtain ⟨Z',d',hd',hb⟩ := ActualFirstConnector.prescribe_pairing L (L.dstRead (V 1)) (β-(α+β)/4)
  have ha' : H.g (H.coverPoint o y) L.k1 W' < α := ha.trans_lt (sub_lt_self _ (div_pos hpos (by norm_num)))
  have hb' : H.g (H.coverPoint o y) L.k1 Z' < β := hb.trans_lt (sub_lt_self _ (div_pos hpos (by norm_num)))
  refine ⟨_,_,W',Z',c',d',hT,hc',hd',h₁.extend (hu'.shortcut hN hc hc' ha'),
    h₂.extend (hv'.shortcut hN hd hd' hb'),?_⟩
  rw [ha,hb]
  linarith only [hpos]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.otherEndScreenThrough.extend
#print axioms EMClassification.ClassificationInput.other_end_screen_arrival_through_patch_propagates_real_leg