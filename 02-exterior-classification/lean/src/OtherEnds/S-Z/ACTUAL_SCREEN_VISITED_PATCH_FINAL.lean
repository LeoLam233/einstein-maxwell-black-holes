import TOD6_OTHER_END_ACTUAL_SCREEN_ARRIVAL_KEEPS_PATCH
import TOD6_OTHER_END_ACTUAL_RETURN_SPHERE_TIMES_SCREEN_JETS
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

/-- The positive transported screen and negative final sphere
accelerations force strict chronology via the visited physical patch.
Only one screen direction must yield a successful endpoint variation. -/
theorem other_end_actual_final_sphere_strict_via_visited_patch
    (A P : Set (actualPathClassCover o))
    {x : actualPathClassCover o} {R : ℝ} (hSph : H.GoodSphere R)
    (s : ℝ) (J : ActualEndUnitSphere → actualPathClassCover o)
    (hJ : Continuous J)
    (he : ∀ u, H.coverPoint o (J u) = H.tailSweep (s,R • u.val))
    (u₀ : ActualEndUnitSphere) (L : H.NormalLeg o x (J u₀))
    (hN : L.world = 0)
    (hn : ∀ w, inner ℝ u₀.val w = 0 →
      H.g (H.coverPoint o (J u₀)) L.k1 (H.tailSpatial s (R • u₀.val) w) = 0)
    (hβ : 0 < H.g (H.coverPoint o (J u₀)) L.k1 (H.tailSpatial s (R • u₀.val) u₀.val))
    (h : otherEndScreenArrivalThrough (H:=H) A P x L.k0) :
    ∃ a ∈ A, ∃ p ∈ P, ∃ b ∈ range J, H.coverStrict o a p ∧ H.coverStrict o p b := by
  obtain ⟨X,Y,W,Z,c,d,hs,hc,hd,h₁,h₂,hp⟩ := h
  obtain ⟨U,V,hu,hv,hU,hV,hS,hT⟩ := L.transport_screen hs
  obtain ⟨r,W',c',hc',hr,hw⟩ := hSph.other_end_final_variation_on_any_actual_sphere_time
    s J hJ he u₀ L.k1 (L.k1_sq.trans hN) hn hβ _ hT.kX hT.XX
  obtain ⟨r',Z',d',hd',hs',hz⟩ := hSph.other_end_final_variation_on_any_actual_sphere_time
    s J hJ he u₀ L.k1 (L.k1_sq.trans hN) hn hβ _ hT.kY hT.YY
  obtain ⟨hu',hv',hg⟩ := NormalLeg.shifted_trials hN hU hV hu hv hS r r'
  have finish {v : ℝ → actualPathClassCover o}
      (hIn : otherEndScreenThrough (H:=H) A P v)
      (hv : ∀ t, v t ∈ range J) :
      ∃ a ∈ A, ∃ p ∈ P, ∃ b ∈ range J, H.coverStrict o a p ∧ H.coverStrict o p b := by
    obtain ⟨e,a,ha,p,hp,hap,hpv⟩ := hIn.exists
    exact ⟨a,ha,p,hp,v e,hv e,hap,hpv⟩
  by_cases ha : H.g (H.coverPoint o (J u₀)) L.k1 W' <
      H.g (H.coverPoint o x) L.k0 W + L.gain (L.shift U r)
  · exact finish (h₁.extend (hu'.shortcut hN hc hc' ha)) hr
  · exact finish (h₂.extend (hv'.shortcut hN hd hd' (by linarith only [hp,hg,hw,hz,ha]))) hs'

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_final_sphere_strict_via_visited_patch