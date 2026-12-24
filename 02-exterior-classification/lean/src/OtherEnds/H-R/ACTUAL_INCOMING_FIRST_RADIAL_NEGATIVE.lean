import TOD6_OTHER_END_ACTUAL_INCOMING_STAYS_ORIGINAL_INNER_SIDE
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
variable {H : ClassificationInput (M:=M) (S:=S)} {o : H.outside} {R : ℝ} {hR : H.R < R}

/-- The native initial null lift at its actual original sphere time
has negative radial pairing. The genuine almost boundary crossing
uses the single tail sheet and the already proved inner-side relation. -/
theorem other_end_actual_incoming_attaining_first_leg_radial_negative
    {J : ActualEndUnitSphere → actualPathClassCover o}
    (D : H.TailSheet o hR J) (hc : IsClosed (H.closedTube R))
    (hJ : ∀ u, actualPathClassProjection o (J u) ∈ H.cutInExterior)
    (hTail : ∀ u, (H.coverPoint o (J u)) ∈ endTail H.selectedEnd.ι H.R)
    (u₀ : ActualEndUnitSphere) (s : ℝ) (q y : actualPathClassCover o)
    (hq : actualPathClassProjection o q ∉ H.closedTube R)
    (hAch : ∀ u, ¬ H.coverStrict o (H.actualCoverOrbitEval o s (J u)) q)
    (L : H.NormalLeg o (H.actualCoverOrbitEval o s (J u₀)) y)
    (hNull : L.world = 0) (hy : H.coverReach o y q)
    (hf : H.TailFloor (R • u₀.val))
    (hn : ∀ w, inner ℝ u₀.val w = 0 →
      H.g (H.coverPoint o (H.actualCoverOrbitEval o s (J u₀))) L.k0
        (H.tailSpatial s (R • u₀.val) w) = 0) :
    H.g (H.coverPoint o (H.actualCoverOrbitEval o s (J u₀))) L.k0
      (H.tailSpatial s (R • u₀.val) u₀.val) < 0 := by
  have h0 := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hq₀ : L.lifted 0 = D.eval (s,H.sphereLabel hR u₀) := by
    rw [D.boundary]
    exact L.lifted_zero
  have havoid (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : L.lifted t ∉ D.openSide := by
    obtain ⟨hl,hr⟩ := L.lifted_between t (Ioo_subset_Icc_self ht)
    refine other_end_actual_incoming_attainer_stays_inside_marked_rim D hc hJ hTail u₀ s q
      hq hAch _ ?_ hl (Relation.ReflTransGen.trans hr hy)
    exact fun h => ht.1.ne (L.lifted_injective h0 (Ioo_subset_Icc_self ht)
      (L.lifted_zero.trans h.symm))
  have hp : L.physical 0 = H.coverPoint o (H.actualCoverOrbitEval o s (J u₀)) :=
    (L.physical_eq h0).trans (congrArg (H.coverPoint o) L.lifted_zero)
  have hPair (w : SpaceModel) :
      H.g (L.physical 0) (velocity L.physical 0) (H.tailSpatial s (R • u₀.val) w) =
      H.g (H.coverPoint o (H.actualCoverOrbitEval o s (J u₀))) L.k0
        (H.tailSpatial s (R • u₀.val) w) :=
    congrArg₂ (fun (z : M) (k : SpaceTimeModel) =>
      H.g z k (H.tailSpatial s (R • u₀.val) w)) hp L.velocity_zero
  apply lt_of_eq_of_lt (hPair _).symm
  exact (D.crossing L hNull u₀ s 0 h0 hq₀ hf havoid
    (fun w hw => (hPair w).trans (hn w hw))).1 rfl

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_incoming_attaining_first_leg_radial_negative