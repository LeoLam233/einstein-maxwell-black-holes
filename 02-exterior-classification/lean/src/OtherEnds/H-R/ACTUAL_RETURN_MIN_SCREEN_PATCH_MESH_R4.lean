import TOD6_OTHER_END_ACTUAL_TWO_ALIGNED_LEGS_SCREEN_PATCH_R4
import TOD6_OTHER_END_ACTUAL_PROMPT_HALF_CHAIN_SCREEN_TRANSFER
import TOD6_OTHER_END_ACTUAL_SCREEN_RESCALE_BOTH
import TOD6_OTHER_END_ACTUAL_SCREEN_VISITED_PATCH_FINAL
import TOD6_OTHER_END_ACTUAL_RETURN_MIN_EXCLUDES_CHRONOLOGY_R2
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

/-- Assemble the actual §4 return contradiction along any finite
normal-station chains, keeping the original spacelike crossing in
the comparison. A favorable positive screen replaces an unnecessary
global affine chart or simultaneous global null variation. -/
theorem other_end_actual_return_minimum_excluded_by_same_prompt_screen_geometry
    (x : SpaceModel) (hx : H.R < ‖x‖) (B : Set H.outside) (hB : IsCompact B)
    (hne : B.Nonempty) (hTail : ∀ q ∈ B, q.val ∈ endTail H.selectedEnd.ι H.R)
    (K : Set H.outside) (p : H.outside)
    (hMin : ∀ q ∈ K, H.otherEndActualForwardArrival B p + H.otherEndActualBackwardArrival B p ≤
      H.otherEndActualForwardArrival B q + H.otherEndActualBackwardArrival B q)
    (A P : Set (actualPathClassCover o))
    (hSource : ∀ a ∈ A, ∃ z ∈ B,
      H.coverPoint o a = H.flow.eval (-(H.otherEndActualBackwardArrival B p)) z.val)
    (hPatch : ∀ a ∈ P, ∃ z ∈ K, ∃ s : ℝ, H.coverPoint o a = H.flow.eval s z.val)
    {a₀ a₁ a q b b₁ : actualPathClassCover o}
    (L₀ : H.NormalLeg o a₀ a₁) (L : H.NormalLeg o a q) (R : H.NormalLeg o q b)
    (h₀ : L₀.world = 0) (hL : L.world = 0) (hR : R.world = 0)
    (hA₀ : otherEndScreenArrival (H:=H) A a₀ L₀.k0)
    (hPre : H.nullChain o a₁ a) (hPost : H.nullChain o b b₁)
    (hNoIn : ¬ H.coverStrict o a₀ q)
    (D : OtherEndMarkedPatchGeometry L R P)
    (s : ℝ) (hs : 0 < s) (hS : R.k0 = s • L.k1)
    {rad : ℝ} (hGood : H.GoodSphere rad)
    (t : ℝ) (J : ActualEndUnitSphere → actualPathClassCover o) (hJ : Continuous J)
    (he : ∀ u, H.coverPoint o (J u) = H.tailSweep (t,rad • u.val))
    (hDest : ∀ u, ∃ z ∈ B,
      H.coverPoint o (J u) = H.flow.eval (H.otherEndActualForwardArrival B p) z.val)
    (u₀ : ActualEndUnitSphere) (R₁ : H.NormalLeg o b₁ (J u₀))
    (h₁ : R₁.world = 0) (hNoOut : ¬ H.coverStrict o q (J u₀))
    (hn : ∀ w, inner ℝ u₀.val w = 0 →
      H.g (H.coverPoint o (J u₀)) R₁.k1 (H.tailSpatial t (rad • u₀.val) w) = 0)
    (hβ : 0 < H.g (H.coverPoint o (J u₀)) R₁.k1 (H.tailSpatial t (rad • u₀.val) u₀.val)) : False := by
  have hA₁ := other_end_same_screen_arrival_propagates_on_true_null_leg A L₀ h₀ hA₀
  have ha : otherEndScreenArrival (H:=H) A a L.k0 :=
    other_end_actual_prompt_real_half_chain_transports_screen_data
      (otherEndScreenArrival (H:=H) A)
      (fun h s hs he => other_end_screen_arrival_positive_rescale h s hs he)
      (fun L hN hS => other_end_same_screen_arrival_propagates_on_true_null_leg A L hN hS)
      L₀ h₀ hA₁ hNoIn hPre L hL Relation.ReflTransGen.refl
  have hb := other_end_actual_two_aligned_legs_transport_screen_through_original_patch A P D hL hR s hs hS ha
  have hb₁ : otherEndScreenArrivalThrough (H:=H) A P b₁ R₁.k0 :=
    other_end_actual_prompt_real_half_chain_transports_screen_data
      (otherEndScreenArrivalThrough (H:=H) A P)
      (fun h s hs he => other_end_screen_arrival_through_positive_rescale h s hs he)
      (fun L hN hS => other_end_screen_arrival_through_patch_propagates_real_leg A P L hN hS)
      R hR hb hNoOut hPost R₁ h₁ Relation.ReflTransGen.refl
  obtain ⟨a,ha,v,hv,b,⟨u,rfl⟩,hav,hvb⟩ :=
    other_end_actual_final_sphere_strict_via_visited_patch A P hGood t J hJ he u₀ R₁ h₁ hn hβ hb₁
  obtain ⟨z₀,hz₀,ha₀⟩ := hSource a ha
  obtain ⟨z₁,hz₁,hbEnd⟩ := hDest u
  obtain ⟨z,hz,s,hvz⟩ := hPatch v hv
  have hChL := actualCoverProjectedChronological_forget H.g H.timeDirection H.outside
    (actualPathClassProjection o) hav
  have hChR := actualCoverProjectedChronological_forget H.g H.timeDirection H.outside
    (actualPathClassProjection o) hvb
  change Chronological H.g H.timeDirection (H.coverPoint o a) (H.coverPoint o v) at hChL
  change Chronological H.g H.timeDirection (H.coverPoint o v) (H.coverPoint o (J u)) at hChR
  rw [ha₀,hvz] at hChL
  rw [hvz,hbEnd] at hChR
  exact H.other_end_original_return_minimum_excludes_open_diamond x hx B hB hne hTail
    K p hMin z hz s ⟨⟨z₀,hz₀,hChL⟩,⟨z₁,hz₁,hChR⟩⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_return_minimum_excluded_by_same_prompt_screen_geometry