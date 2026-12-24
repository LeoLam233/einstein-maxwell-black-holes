import TOD4_S1_ACTUAL_VISIBLE_WEAK_HEIGHT_FROM_OLD_SIDES
import Mathlib.Topology.Connected.Clopen

/-! The one-sided rules used by the weak height come from the
two open original sides and from a unique physical crossing.
No monotonicity of the original Killing time is substituted
for the chosen strictly timelike vertical. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

theorem actualS1_one_original_vertical_has_initial_past_and_final_future
    (l r : ℝ) (P F S : Set ℝ) (pO : IsOpen P) (fO : IsOpen F)
    (PF : Disjoint P F) (PS : Disjoint P S)
    (cover : ∀ t∈Ioo l r,t∈P∨t∈F∨t∈S)
    (unique : ∀ a∈Ioo l r,∀ b∈Ioo l r,a∈S→b∈S→a=b)
    (cross : ∀ t∈Ioo l r,t∈S→
      (∀ᶠ u in 𝓝[<] t,u∈P) ∧ (∀ᶠ u in 𝓝[>] t,u∈F)) :
    (∀ u∈Ioo l r,∀ t∈Ioo l r,u<t→t∈P→u∈P) ∧
    (∀ t∈Ioo l r,t∈S→∀ u∈Ioo l r,u<t→u∈P) ∧
    (∀ t∈Ioo l r,t∈S→∀ u∈Ioo l r,t<u→u∈F) := by
  have sides (V : Set ℝ) (Vc : IsPreconnected V) (L : V⊆Ioo l r)
      (E : ∀ z∈V,z∉S) : V⊆P∨V⊆F := by
    apply IsPreconnected.subset_or_subset pO fO PF ?_ Vc
    intro z Z
    rcases cover z (L Z) with H|H|H
    · exact Or.inl H
    · exact Or.inr H
    · exact (E z Z H).elim
  by_cases E : (Ioo l r∩S).Nonempty
  · obtain ⟨c,C,CS⟩ := E
    have sn z (Z : z∈Ioo l r) (hz : z≠c) : z∉S :=
      fun ZS=>hz (unique z Z c C ZS CS)
    have below : Ioo l c⊆P := by
      have C₁ := (cross c C CS).1
      have L : ∀ᶠ u in 𝓝[<] c,l<u :=
        (show ∀ᶠ u in 𝓝 c,l<u from Ioi_mem_nhds C.1).filter_mono nhdsWithin_le_nhds
      have U : ∀ᶠ u in 𝓝[<] c,u<c := self_mem_nhdsWithin
      obtain ⟨u,U₁,U₂,Pu⟩ : ∃ u : ℝ,l<u ∧ u<c ∧ u∈P :=
        (L.and (U.and C₁)).exists
      rcases sides (Ioo l c) isPreconnected_Ioo (fun z Z=>⟨Z.1,Z.2.trans C.2⟩)
        (fun z Z=>sn z ⟨Z.1,Z.2.trans C.2⟩ Z.2.ne) with H|H
      · exact H
      · exact (Set.disjoint_left.mp PF Pu (H ⟨U₁,U₂⟩)).elim
    have above : Ioo c r⊆F := by
      have C₂ := (cross c C CS).2
      have L : ∀ᶠ u in 𝓝[>] c,c<u := self_mem_nhdsWithin
      have U : ∀ᶠ u in 𝓝[>] c,u<r :=
        (show ∀ᶠ u in 𝓝 c,u<r from Iio_mem_nhds C.2).filter_mono nhdsWithin_le_nhds
      obtain ⟨u,U₁,U₂,Fu⟩ : ∃ u : ℝ,c<u ∧ u<r ∧ u∈F :=
        (L.and (U.and C₂)).exists
      rcases sides (Ioo c r) isPreconnected_Ioo (fun z Z=>⟨C.1.trans Z.1,Z.2⟩)
        (fun z Z=>sn z ⟨C.1.trans Z.1,Z.2⟩ Z.1.ne') with H|H
      · exact (Set.disjoint_left.mp PF (H ⟨U₁,U₂⟩) Fu).elim
      · exact H
    refine ⟨?_,?_,?_⟩
    · intro u U t T ut Pt
      have tc : t<c := by
        rcases lt_trichotomy t c with H|H|H
        · exact H
        · exact (Set.disjoint_left.mp PS Pt (H.symm ▸ CS)).elim
        · exact (Set.disjoint_left.mp PF Pt (above ⟨H,T.2⟩)).elim
      exact below ⟨U.1,ut.trans tc⟩
    · intro t T TS u U ut
      rw [unique t T c C TS CS] at ut
      exact below ⟨U.1,ut⟩
    · intro t T TS u U tu
      rw [unique t T c C TS CS] at tu
      exact above ⟨tu,U.2⟩
  · have noS : ∀ t∈Ioo l r,t∉S := fun t T H=>E ⟨t,T,H⟩
    refine ⟨?_,fun t T TS=> (noS t T TS).elim,fun t T TS=> (noS t T TS).elim⟩
    intro u U t T _ Pt
    rcases sides (Ioo l r) isPreconnected_Ioo Subset.rfl noS with H|H
    · exact H U
    · exact (Set.disjoint_left.mp PF Pt (H T)).elim

theorem actualS1_same_crossing_data_produces_continuous_weak_visible_height
    {X : Type*} [TopologicalSpace X] (l r : X→ℝ) (Lc : Continuous l) (Rc : Continuous r)
    (L : ∀ x,l x≤r x) (P F S : Set (ℝ×X))
    (pO : IsOpen P) (fO : IsOpen F) (PF : Disjoint P F) (PS : Disjoint P S)
    (cover : ∀ x t,t∈Ioo (l x) (r x)→(t,x)∈P∨(t,x)∈F∨(t,x)∈S)
    (unique : ∀ x a b,a∈Ioo (l x) (r x)→b∈Ioo (l x) (r x)→
      (a,x)∈S→(b,x)∈S→a=b)
    (inside : ∀ x t,(t,x)∈S→t∈Ioo (l x) (r x))
    (cross : ∀ x t,(t,x)∈S→
      (∀ᶠ u in 𝓝[<] t,(u,x)∈P) ∧ (∀ᶠ u in 𝓝[>] t,(u,x)∈F)) :
    Continuous (actualS1VisibleWeakHeight l r P) := by
  have W (x : X) := actualS1_one_original_vertical_has_initial_past_and_final_future
    (l x) (r x) ((fun t=>(t,x))⁻¹' P) ((fun t=>(t,x))⁻¹' F) ((fun t=>(t,x))⁻¹' S)
    (pO.preimage (continuous_id.prodMk continuous_const))
    (fO.preimage (continuous_id.prodMk continuous_const))
    (by rw [Set.disjoint_left]; intro t A B; exact Set.disjoint_left.mp PF A B)
    (by rw [Set.disjoint_left]; intro t A B; exact Set.disjoint_left.mp PS A B)
    (cover x) (fun a A b B=>unique x a b A B) (fun t _=>cross x t)
  apply actualS1_same_weak_height_is_continuous_by_open_original_sides l r Lc Rc L P F S pO fO PF
    (fun x u t U T A B=>(W x).1 u U t T A B) cover
  · intro x t T u U H
    exact (W x).2.1 t (inside x t T) T u U H
  · intro x t T u U H
    exact (W x).2.2 t (inside x t T) T u U H

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualS1_one_original_vertical_has_initial_past_and_final_future
#print axioms EMClassification.Tod4.actualS1_same_crossing_data_produces_continuous_weak_visible_height
