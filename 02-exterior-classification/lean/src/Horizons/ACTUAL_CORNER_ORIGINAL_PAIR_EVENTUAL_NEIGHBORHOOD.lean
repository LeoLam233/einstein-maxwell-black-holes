import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_GRADIENT_PAIR_CLUSTER_R3

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Every actual height-gradient pair sufficiently near the original
corner is close to the set of possible limiting pairs. Otherwise
the real compact gradient bounds extract a forbidden limiting pair. -/
theorem horizon_corner_original_pair_eventually_in_any_open_limit_neighborhood
    (W : Set SpaceModel) (p q : SpaceModel → ℝ) (K L : NNReal)
    (hp : LipschitzWith K p) (hq : LipschitzWith L q)
    (N : Set OriginalCornerGradientPair) (hN : IsOpen N)
    (hCover : horizonOriginalCornerGradientPairs W p q ⊆ N) :
    ∀ᶠ x in 𝓝 (0:SpaceModel), x ∈ W → (fderiv ℝ p x,fderiv ℝ q x) ∈ N := by
  classical
  let V : Set SpaceModel := {x | x ∈ W ∧ (fderiv ℝ p x,fderiv ℝ q x) ∉ N}
  by_contra h
  have hCl : (0 : SpaceModel) ∈ closure V := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    by_contra hNo
    apply h
    filter_upwards [hU] with x hx hxW
    by_contra hxF
    exact hNo ⟨x,hx,hxW,hxF⟩
  obtain ⟨A,hA⟩ := horizon_actual_corner_original_gradient_limit_pairs_nonempty V p q hCl K L hp hq
  obtain ⟨s,hs,hs0,hSA⟩ := hA
  have hIn : A ∈ horizonOriginalCornerGradientPairs W p q :=
    ⟨s,fun j => (hs j).1,hs0,hSA⟩
  have hNot : A ∈ Nᶜ := hN.isClosed_compl.mem_of_tendsto hSA
    (Eventually.of_forall (fun j => (hs j).2))
  exact hNot (hCover hIn)

end
end EMClassification
#print axioms EMClassification.horizon_corner_original_pair_eventually_in_any_open_limit_neighborhood
