import TOD2_REALIZATION_ACTUAL_CO_FINAL_COMPACT_END_LABELS_R3

/-! If the fixed cofinal physical compact complements have the
same separated, nested component labels, these are exactly the
original topological ends. No additional possible inverse-limit
choice is hidden by using the particular exhaustion. -/
namespace EMClassification.ConverseGlue
open Set Function
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X I:Type*} [TopologicalSpace X]

theorem actual_native_marked_cofinal_components_are_exactly_all_original_ends
    (K:ℕ→{K:Set X // IsCompact K})
    (mon:∀n m,n≤m→(K n).val⊆(K m).val)
    (cofinal:∀V:{K:Set X // IsCompact K},∃n,V.val⊆(K n).val)
    (C:ℕ→I→Set X) (nest:∀i,Antitone (fun n=>C n i))
    (component:∀n i,∃x∈(K n).valᶜ,C n i=connectedComponentIn (K n).valᶜ x)
    (cover:∀n x,x∈(K n).valᶜ→∃i,x∈C n i)
    (dis:∀n i j,i≠j→Disjoint (C n i) (C n j)) :
    ∃E:I≃TopologicalEnd X,∀i n,(E i).side (K n)=C n i := by
  classical
  have h (i:I) := actual_original_one_native_nested_component_is_one_topological_end
    K cofinal (fun n=>C n i) (nest i) (fun n=>component n i)
  let E:=fun i:I=>(h i).choose
  have mark (i:I) (n:ℕ):(E i).side (K n)=C n i:=(h i).choose_spec n
  have ne (n:ℕ) (i:I):(C n i).Nonempty := by
    obtain ⟨x,T,X⟩:=component n i
    exact ⟨x,X.symm ▸ mem_connectedComponentIn T⟩
  have inj : Injective E := by
    intro i j H
    by_contra! IJ
    obtain ⟨x,xi⟩:=ne 0 i
    have e : C 0 i=C 0 j := (mark i 0).symm.trans
      ((congrArg (fun e:TopologicalEnd X=>e.side (K 0)) H).trans (mark j 0))
    exact (Set.disjoint_left.mp (dis 0 i j IJ)) xi (e ▸ xi)
  have found (F:TopologicalEnd X) (n:ℕ):∃i,F.side (K n)=C n i := by
    obtain ⟨x,X,Fs⟩:=F.component (K n)
    obtain ⟨i,I⟩:=cover n x X
    obtain ⟨y,_,Ys⟩:=component n i
    exact ⟨i,Fs.trans ((actual_compact_complement_components_equal_from_common_point
      (K n) x y x (mem_connectedComponentIn X) (Ys ▸ I)).trans Ys.symm)⟩
  have surj : Surjective E := by
    intro F
    obtain ⟨i,I⟩:=found F 0
    refine ⟨i,actual_original_TopologicalEnd_eq_of_cofinal_native_sides K cofinal (E i) F fun n=>?_⟩
    obtain ⟨j,J⟩:=found F n
    have Cji : C n j⊆C 0 i := by
      rw [←J,←I]
      exact F.compatible (K 0) (K n) (mon 0 n (Nat.zero_le n))
    have ij:i=j := by
      by_contra! N
      obtain ⟨x,X⟩:=ne n j
      exact (Set.disjoint_left.mp (dis 0 i j N)) (Cji X) (nest j (Nat.zero_le n) X)
    exact (mark i n).trans (ij.symm ▸ J.symm)
  exact ⟨Equiv.ofBijective E ⟨inj,surj⟩,mark⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_native_marked_cofinal_components_are_exactly_all_original_ends
