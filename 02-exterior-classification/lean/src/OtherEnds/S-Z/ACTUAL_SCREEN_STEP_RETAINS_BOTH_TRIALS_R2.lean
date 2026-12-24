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

/-- Keep the true trials themselves and the exact new lifted curves,
not just the unmarked strict relation. Later a pair of such retained
trials can use a single shared varied joint to visit the patch. -/
theorem other_end_actual_screen_step_retains_both_trials_with_same_positive_budget
    {x y : actualPathClassCover o} (L : H.NormalLeg o x y)
    (hN : L.world = 0) {X Y : SpaceTimeModel} (W Z : SpaceTimeModel)
    (hs : LightScreen (H.g (H.coverPoint o x)) L.k0 X Y)
    (hp : 0 < H.g (H.coverPoint o x) L.k0 W + H.g (H.coverPoint o x) L.k0 Z) :
    ∃ (X' Y' : SpaceTimeModel) (u v : ℝ → SpaceTimeModel) (W' Z' : SpaceTimeModel) (c' d' : ℝ → actualPathClassCover o),
      L.Trial X X' u ∧ L.Trial Y Y' v ∧
      LightScreen (H.g (H.coverPoint o y)) L.k1 X' Y' ∧
      H.CoverJet2 o y X' W' c' ∧ H.CoverJet2 o y Y' Z' d' ∧
      H.g (H.coverPoint o y) L.k1 W' < H.g (H.coverPoint o x) L.k0 W + L.gain u ∧
      H.g (H.coverPoint o y) L.k1 Z' < H.g (H.coverPoint o x) L.k0 Z + L.gain v ∧
      0 < H.g (H.coverPoint o y) L.k1 W' + H.g (H.coverPoint o y) L.k1 Z' := by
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
  refine ⟨_,_,_,_,W',Z',c',d',hu',hv',hT,hc',hd',ha',hb',?_⟩
  rw [ha,hb]
  linarith only [hpos]

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_screen_step_retains_both_trials_with_same_positive_budget