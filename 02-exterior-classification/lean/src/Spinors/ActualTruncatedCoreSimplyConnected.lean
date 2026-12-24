import integration_tod3.SpinActualTopologicalCollarClamp

/-! The compact truncation cut along finitely many pairwise disjoint
actual product collars retains the original simple connectivity.
This supplies the simply connected core in C30R L4828–4831, once
the finite physical collar cover is produced upstream. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000

variable {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def actualCollarTruncationCore (C : I→ActualTopologicalProductCollar X Y)
    (b : I→ℝ) (J : Finset I) : Set X :=
  {x|∀ i∈J,x∈(C i).closedCore (b i)}

theorem actual_clamp_preserves_other_truncations
    (C : I→ActualTopologicalProductCollar X Y) (b : I→ℝ)
    (hb : ∀ i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X)))
    {i j : I} (ne : i≠j) {x : X} (hx : x∈(C j).closedCore (b j)) :
    (C i).clampToCore (b i) (hb i) x∈(C j).closedCore (b j) := by
  by_cases H : x∈((C i).U : Set X)
  · intro h
    have h' := (C i).clamp_on_collar_image (b i) (hb i) H
    exact (Set.disjoint_left.mp (sep ne) h' h).elim
  · rw [(C i).clamp_outside_collar_is_identity (b i) (hb i) H]
    exact hx

theorem actual_finite_collar_clamps_retract
    (C : I→ActualTopologicalProductCollar X Y) (b : I→ℝ)
    (hb : ∀ i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X)))
    (J : Finset I) :
    ∃ r : X→X,Continuous r ∧ (∀ x,r x∈actualCollarTruncationCore C b J) ∧
      ∀ x∈actualCollarTruncationCore C b J,r x=x := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨id,continuous_id,fun _ i hi=>(Finset.notMem_empty i hi).elim,fun _ _=>rfl⟩
  | @insert i J hi IH =>
    obtain ⟨r,hC,rJ,rfix⟩ := IH
    let s := (C i).clampToCore (b i) (hb i) ∘ r
    refine ⟨s,((C i).actual_collar_clamp_continuous (b i) (hb i)).comp hC,?_,?_⟩
    · intro x j hj
      rcases Finset.mem_insert.mp hj with eq|hj
      · subst j
        exact (C i).clamp_lands_in_actual_truncation (b i) (hb i) (r x)
      · have ne : i≠j := fun e=>hi (e.symm ▸ hj)
        exact actual_clamp_preserves_other_truncations C b hb sep ne (rJ x j hj)
    · intro x hx
      have h : x∈actualCollarTruncationCore C b J := fun j hj=>hx j (Finset.mem_insert_of_mem hj)
      change (C i).clampToCore (b i) (hb i) (r x)=x
      rw [rfix _ h]
      exact (C i).clamp_fixes_truncation (b i) (hb i) (hx i (Finset.mem_insert_self _ _))

theorem actual_finite_physical_collars_keep_truncation_simply_connected
    [SimplyConnectedSpace X] (C : I→ActualTopologicalProductCollar X Y) (b : I→ℝ)
    (hb : ∀ i,(C i).lower<b i)
    (sep : Pairwise (fun i j=>Disjoint ((C i).U : Set X) ((C j).U : Set X))) (J : Finset I) :
    SimplyConnectedSpace (actualCollarTruncationCore C b J) := by
  obtain ⟨r,rc,into,fix⟩ := actual_finite_collar_clamps_retract C b hb sep J
  let K := actualCollarTruncationCore C b J
  let rr : X→K := fun x=>⟨r x,into x⟩
  have C' : Continuous rr := rc.subtype_mk (fun x=>into x)
  have L : LeftInverse rr Subtype.val := fun x=>Subtype.ext (fix x.val x.property)
  exact actual_simply_connected_retract Subtype.val rr continuous_subtype_val C' L

#print axioms actual_finite_collar_clamps_retract
#print axioms actual_finite_physical_collars_keep_truncation_simply_connected
end
end EMClassification.Tod3.SpinObstruction
