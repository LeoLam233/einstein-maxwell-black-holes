import GEODESIC_ACTUAL_NO_CORNER
import TOD6_OTHER_END_ACTUAL_RETURN_MIN_EXCLUDES_CHRONOLOGY_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_AMBIENT_PUSHUP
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

/-- A true return minimizer admits no variation of its meeting point
within the same stationary sweep that shortens both adjacent null
links. The unaffected causal buffers keep the original sphere endpoints. -/
theorem other_end_actual_return_minimizer_excludes_both_cut_jet_signs
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖) (B : Set H.outside) (hB : IsCompact B)
    (hne : B.Nonempty) (hTail : ∀ q ∈ B, q.val ∈ endTail H.selectedEnd.ι H.R)
    (K : Set H.outside) (p : H.outside)
    (hMin : ∀ q ∈ K, H.otherEndActualForwardArrival B p + H.otherEndActualBackwardArrival B p ≤
      H.otherEndActualForwardArrival B q + H.otherEndActualBackwardArrival B q)
    {o : H.outside} {a q b : actualPathClassCover o}
    (L : H.NormalLeg o a q) (R : H.NormalLeg o q b)
    (hl : L.world = 0) (hr : R.world = 0)
    (A₀ A₁ : H.outside) (hA₀ : A₀ ∈ B) (hA₁ : A₁ ∈ B)
    (h0 : CausalReach H.g H.timeDirection
      (H.flow.eval (-(H.otherEndActualBackwardArrival B p)) A₀.val) (H.coverPoint o a))
    (h1 : CausalReach H.g H.timeDirection (H.coverPoint o b)
      (H.flow.eval (H.otherEndActualForwardArrival B p) A₁.val))
    {w : TVec (H.coverPoint o q)} {c : ℝ → actualPathClassCover o}
    (h : H.CoverJet o q w c)
    (hPatch : ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∃ d ∈ K, ∃ s : ℝ, H.coverPoint o (c t) = H.flow.eval s d.val)
    (hL : H.g (H.coverPoint o q) L.k1 w < 0)
    (hR : 0 < H.g (H.coverPoint o q) R.k0 w) : False := by
  have hp := actual_ambient_causal_absorbs_strict H.g H.g_smooth H.lorentz
    H.timeDirection H.direction_continuous H.timelike_direction h0
  have hs := actual_ambient_causal_absorbs_strict H.g H.g_smooth H.lorentz
    H.timeDirection H.direction_continuous H.timelike_direction h1
  obtain ⟨t,⟨ha,hb⟩,d,hd,s,hds⟩ :=
    (((L.shorten_end hl h hL).and (R.shorten_start hr h hR)).and hPatch).exists
  have hFirst := hp.2 (H.coverPoint o (c t)) (actualCoverProjectedChronological_forget H.g H.timeDirection H.outside (actualPathClassProjection o) ha)
  have hLast := hs.1 (H.coverPoint o (c t)) (actualCoverProjectedChronological_forget H.g H.timeDirection H.outside (actualPathClassProjection o) hb)
  rw [hds] at hFirst hLast
  exact H.other_end_original_return_minimum_excludes_open_diamond x hx B hB hne hTail
    K p hMin d hd s ⟨⟨A₀,hA₀,hFirst⟩,⟨A₁,hA₁,hLast⟩⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_return_minimizer_excludes_both_cut_jet_signs