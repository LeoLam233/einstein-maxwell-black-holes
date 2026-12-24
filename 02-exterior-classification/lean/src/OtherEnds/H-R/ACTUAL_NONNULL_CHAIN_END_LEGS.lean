import GEODESIC_ACTUAL_LIGHT_CHAIN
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
variable (H : ClassificationInput (M:=M) (S:=S)) (o : H.outside)

/-- Keep genuine first and last normal legs at the common return
point. The complementary portions remain in the same lifted null
chain; no single normal chart covering the whole ray is assumed. -/
theorem other_end_actual_nontrivial_null_chain_first_last
    {a b : actualPathClassCover o} (h : H.nullChain o a b) (hne : a ≠ b) :
    (∃ q, ∃ L : H.NormalLeg o a q, L.world = 0 ∧ H.nullChain o q b) ∧
      ∃ q, ∃ L : H.NormalLeg o q b, L.world = 0 ∧ H.nullChain o a q := by
  constructor
  · induction h with
    | refl => exact (hne rfl).elim
    | @tail u v hp hL ih =>
      by_cases e : a = u
      · subst u
        obtain ⟨L,hw⟩ := hL
        exact ⟨v,L,hw,Relation.ReflTransGen.refl⟩
      · obtain ⟨q,L,hL₀,hL₁⟩ := ih e
        exact ⟨q,L,hL₀,hL₁.tail hL⟩
  · cases h with
    | refl => exact (hne rfl).elim
    | @tail u v hp hL =>
      obtain ⟨L,hw⟩ := hL
      exact ⟨u,L,hw,hp⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_nontrivial_null_chain_first_last