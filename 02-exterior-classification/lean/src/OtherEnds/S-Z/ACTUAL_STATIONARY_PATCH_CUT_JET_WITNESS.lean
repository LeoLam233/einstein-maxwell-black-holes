import TOD6_OTHER_END_ACTUAL_PATCH_PROJECTED_FIRST_LIFT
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

/-- The original stationary variation of a point of the minimizing
slice can be read in the fixed normal station at its lift. The curve
stays registered to the same old physical set K, including an
arbitrary stationary time, rather than a different abstract slice. -/
theorem other_end_actual_stationary_patch_first_jet_has_same_cover_witness
    {q : actualPathClassCover o} (D : H.NormalStation o) (hq : q ∈ D.site)
    (K : Set H.outside) (f : ℝ → M) (h0 : f 0 = H.coverPoint o q)
    (hd : MDifferentiableAt RModel STModel f 0) (w : TVec (H.coverPoint o q))
    (hw : velocity f 0 = w)
    (hPatch : ∀ᶠ t in 𝓝 (0:ℝ), ∃ z ∈ K, ∃ s : ℝ, f t = H.flow.eval s z.val) :
    ∃ c : ℝ → actualPathClassCover o, H.CoverJet o q w c ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ z ∈ K, ∃ s : ℝ, H.coverPoint o (c t) = H.flow.eval s z.val := by
  obtain ⟨c,hc,he⟩ := D.other_end_actual_lift_first_preserves_projected_path hq f h0 hd
  refine ⟨c,hw ▸ hc,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,hPatch.filter_mono nhdsWithin_le_nhds] with t ht hP
  obtain ⟨z,hz,s,heq⟩ := hP
  exact ⟨z,hz,s,ht.trans heq⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_stationary_patch_first_jet_has_same_cover_witness