import TOD4_GRAPH_ACTUAL_CLOSED_FILLING_SMOOTH_PARTITION_R2

/-! A fixed compact physical mask has a larger smooth cut-off
inside the same original open chart. The second mask keeps
the patched smooth loads on the actual atlas while leaving
their target source unchanged. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [SecondCountableTopology B] [IsManifold CutModel ∞ B]

theorem actualFilling_compact_mask_has_second_smooth_buffer
    (K O : Set B) (Kc : IsCompact K) (Oo : IsOpen O) (KO : K⊆O) :
    ∃ η : B→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ η ∧ HasCompactSupport η ∧
      tsupport η⊆O ∧ (∀ x∈K,η x=1) ∧ ∀ x,η x∈Icc (0:ℝ) 1 := by
  classical
  let _ : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace SpaceModel B
  have l (x : K) : ∃ C : Set B,IsCompact C ∧ x.val∈interior C ∧ C⊆O :=
    exists_compact_subset Oo (KO x.property)
  choose C Cc Cin CS using l
  obtain ⟨N,cover⟩ := Kc.elim_finite_subcover (fun x : K=>interior (C x))
    (fun _=>isOpen_interior) (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,Cin ⟨x,hx⟩⟩)
  let L := ⋃ p∈N,C p
  have finite (D : Finset K) : IsCompact (⋃ p∈D,C p) := by
    induction D using Finset.induction_on with
    | empty => simpa only [Finset.notMem_empty,iUnion_false,iUnion_empty] using (isCompact_empty : IsCompact (∅ : Set B))
    | @insert i P _h hp =>
      have E : (⋃ p∈insert i P,C p)=C i∪⋃ p∈P,C p := by
        ext x
        simp only [mem_iUnion,mem_union,Finset.mem_insert]
        constructor
        · rintro ⟨j,rfl|h,xj⟩
          · exact Or.inl xj
          · exact Or.inr ⟨j,h,xj⟩
        · rintro (hi|⟨j,h,hj⟩)
          · exact ⟨i,Or.inl rfl,hi⟩
          · exact ⟨j,Or.inr h,hj⟩
      rw [E]
      exact (Cc i).union hp
  have Lc : IsCompact L := finite N
  have LO : L⊆O := by
    intro y hy
    obtain ⟨p,hy⟩ := mem_iUnion.mp hy
    obtain ⟨_,hy⟩ := mem_iUnion.mp hy
    exact CS p hy
  have KL : K⊆interior L := by
    intro x hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp (cover hx)
    obtain ⟨P,h⟩ := mem_iUnion.mp hp
    exact interior_mono (fun q hq=>mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨P,hq⟩⟩) h
  obtain ⟨b,b₁,b₀,bI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior CutModel
    (n:=(⊤ : ENat)) Kc.isClosed KL
  have S : support (b:B→ℝ)⊆L := fun y hy=>by
    by_contra n
    exact hy (b₀ y n)
  have T : tsupport (b:B→ℝ)⊆L := closure_minimal S Lc.isClosed
  refine ⟨b,b.contMDiff,Lc.of_isClosed_subset isClosed_closure T,T.trans LO,?_,bI⟩
  intro x hx
  have h : 𝓝 x≤𝓝ˢ K := nhds_le_nhdsSet_iff.mpr hx
  exact (b₁.filter_mono h).self_of_nhds

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_compact_mask_has_second_smooth_buffer