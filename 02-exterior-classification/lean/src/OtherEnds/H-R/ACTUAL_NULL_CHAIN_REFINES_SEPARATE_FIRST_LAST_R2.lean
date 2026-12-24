import TOD6_OTHER_END_ACTUAL_NONNULL_CHAIN_END_LEGS
import GEODESIC_ACTUAL_LIFTED_RADIAL_PIECE_R2
import DOC_ACTUAL_SIMPLY_CONNECTED_R2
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

/-- Refine a genuine prompt chain to include separate first and last
links even when the original chain used just one normal chart. A true
interior point of its first affine arc forces the refinement without
moving or replacing either physical endpoint. -/
theorem other_end_actual_prompt_null_chain_has_first_last_and_middle
    (H : ClassificationInput (M:=M) (S:=S)) (o : H.outside)
    {a b : actualPathClassCover o}
    (h : H.nullChain o a b) (hne : a ≠ b) (hNo : ¬ H.coverStrict o a b) :
    ∃ x y : actualPathClassCover o, ∃ L : H.NormalLeg o a x, ∃ R : H.NormalLeg o y b,
      L.world = 0 ∧ R.world = 0 ∧ H.nullChain o x y := by
  obtain ⟨u,N,_,hPost⟩ := (H.other_end_actual_nontrivial_null_chain_first_last o h hne).1
  let t : ℝ := 1/2
  let m := N.lifted t
  have ht : t ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num [t]
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨hA,hM⟩ := N.lifted_between t (Ioo_subset_Icc_self ht)
  have hB := Relation.ReflTransGen.trans hM (ActualFirstConnector.null_prefix hPost)
  have hma : a ≠ m := fun he => ht.1.ne
    (N.lifted_injective h0 (Ioo_subset_Icc_self ht) (N.lifted_zero.trans he))
  have hmu : m ≠ u := fun he => ht.2.ne
    (N.lifted_injective (Ioo_subset_Icc_self ht) h1 (he.trans N.lifted_one.symm))
  have hmb : m ≠ b := fun he => hmu
    (H.coverReach_antisymm o hM (he.symm ▸ ActualFirstConnector.null_prefix hPost))
  have hNoA : ¬ H.coverStrict o a m := fun h' => hNo ((H.actualCover_pushup o hB).1 _ h')
  have hNoB : ¬ H.coverStrict o m b := fun h' => hNo ((H.actualCover_pushup o hA).2 _ h')
  have hLeft := nullChain_of_achronal (H.normalChain_reach o hA) hNoA
  have hRight := nullChain_of_achronal (H.normalChain_reach o hB) hNoB
  obtain ⟨x,L,hL,hX⟩ := (H.other_end_actual_nontrivial_null_chain_first_last o hLeft hma).1
  obtain ⟨y,R,hR,hY⟩ := (H.other_end_actual_nontrivial_null_chain_first_last o hRight hmb).2
  exact ⟨x,y,L,R,hL,hR,Relation.ReflTransGen.trans hX hY⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_prompt_null_chain_has_first_last_and_middle