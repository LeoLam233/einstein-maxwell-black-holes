import RAY_ACTUAL_ATTAIN_AND_CROSS_R2
import TOD6_OTHER_END_ACTUAL_ARRIVAL_STATIONARY_SUM_R2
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

/-- The actual forward return threshold to the original comparison
sphere lies on its true chronological frontier. Nearby original
stationary translates of the same event approach from the strict
past even if that event's own Killing vector is spacelike. -/
theorem other_end_actual_forward_return_is_original_sphere_frontier
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖) {R : ℝ} (hR : H.R < R)
    (B : Set H.outside) (hB : B = range (H.actualSphereChart hR)) (hne : B.Nonempty)
    (hTail : ∀ z ∈ B, z.val ∈ endTail H.selectedEnd.ι H.R)
    (p : H.outside) :
    p.val ∈ frontier (H.spherePast hR (H.otherEndActualForwardArrival B p)) := by
  let φ := stationaryRestriction H.flow H.outside H.outside_stationary
  let t := H.otherEndActualForwardArrival B p
  have hComp : IsCompact B := by
    rw [hB, show H.actualSphereChart hR = H.sphereAt hR 0 by
      funext a
      apply Subtype.ext
      exact (H.flow.zero _).symm]
    exact H.sphereAt_compact hR 0
  have ha := (H.other_end_actual_forward_arrival_continuous_and_attained x hx B hComp hne hTail).2
  have hRead (q : H.outside) :
      q.val ∈ H.spherePast hR t ↔
        ∃ z ∈ B, Chronological H.g H.timeDirection q.val (H.flow.eval t z.val) := by
    change (∃ u ∈ Subtype.val '' range (H.sphereAt hR t),
      Chronological H.g H.timeDirection q.val u) ↔ _
    constructor
    · rintro ⟨u,⟨v,⟨a,rfl⟩,rfl⟩,hu⟩
      exact ⟨H.actualSphereChart hR a,hB.symm ▸ mem_range_self a,hu⟩
    · rintro ⟨z,hz,hq⟩
      rw [hB] at hz
      obtain ⟨a,rfl⟩ := hz
      exact ⟨_,⟨H.sphereAt hR t a,mem_range_self a,rfl⟩,hq⟩
  have hout : p.val ∉ H.spherePast hR t := fun h => (lt_irrefl t) ((ha t p).1.mpr ((hRead p).mp h))
  have hLim : Tendsto (fun s : ℝ => H.flow.eval s p.val) (𝓝[<] (0:ℝ)) (𝓝 p.val) := by
    have hc : Continuous (fun s : ℝ => H.flow.eval s p.val) :=
      H.flow_smooth.continuous.comp (continuous_id.prodMk continuous_const)
    have h := hc.continuousAt (x:=0)
    rw [ContinuousAt,H.flow.zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hin : ∀ᶠ s in 𝓝[<] (0:ℝ), H.flow.eval s p.val ∈ H.spherePast hR t := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hst := (H.other_end_actual_arrival_time_shifts_and_sum_is_stationary x hx B hComp hne hTail s p).1
    have hlt : H.otherEndActualForwardArrival B (φ s p) < t := by
      rw [hst]
      exact add_lt_of_neg_right _ hs
    exact (hRead (φ s p)).mpr ((ha t (φ s p)).1.mp hlt)
  exact ⟨mem_closure_of_tendsto hLim hin,fun h => hout (interior_subset h)⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_forward_return_is_original_sphere_frontier