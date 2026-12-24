import TOD4_GRAPH_ACTUAL_FILLING_CONTACT_EXISTENTIAL_CLOSEDNESS_R2

open Set Filter Function Topology
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- Finite disjoint attached original collars retract onto their
own comparison surfaces. The same point of the uncut core is
fixed, so the comparison region is connected in its own physical
topology, not in separate model pieces. -/
theorem actualGraph_same_finite_true_end_collars_retract_onto_original_comparison_region
    {Q I : Type*} [TopologicalSpace Q] [Finite I] [PreconnectedSpace Q]
    (U B T : I→Set Q)
    (Uo : ∀ i,IsOpen (U i)) (Bc : ∀ i,IsClosed (B i))
    (BU : ∀ i,B i⊆U i) (TB : ∀ i,T i⊆B i)
    (separate : Pairwise (Disjoint on U))
    (r : I→Q→Q) (rC : ∀ i,ContinuousOn (r i) (U i))
    (agree : ∀ (i : I) (x : Q), x ∈ U i → x ∉ T i → r i x = x)
    (safe : ∀ (i : I) (x : Q), x ∈ U i → r i x ∈ U i ∧ r i x ∉ T i) :
    let K := (⋃ i,T i)ᶜ
    ∃ R : Q→Q,Continuous R ∧ (∀ x∈K,R x=x) ∧ range R=K ∧ IsPreconnected K := by
  classical
  intro K
  let R := fun x=>if H:∃ i,x∈B i then r (Classical.choose H) x else x
  have one (i : I) (x : Q) (X : x∈U i) : R x=r i x := by
    by_cases H : ∃ j,x∈B j
    · have J := Classical.choose_spec H
      have h : Classical.choose H=i := by
        by_contra N
        exact Set.disjoint_left.mp (separate N) (BU _ J) X
      rw [show R x=r (Classical.choose H) x from dite_eq_left H,h]
    · have N : x∉T i := fun Y=>H ⟨i,TB _ Y⟩
      rw [agree i x X N]
      exact dite_eq_right H
  have out (x : Q) (X : x∉⋃ i,B i) : R x=x :=
    dite_eq_right (fun ⟨i,I⟩=>X (mem_iUnion.mpr ⟨i,I⟩))
  have rc : Continuous R := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases X : x∈⋃ i,U i
    · obtain ⟨i,I⟩ := mem_iUnion.mp X
      exact ((rC i).continuousAt ((Uo i).mem_nhds I)).congr
        (((Uo i).eventually_mem I).mono (fun y Y=>(one i y Y).symm))
    · have bx : x∉⋃ i,B i := fun h=>by
        obtain ⟨i,I⟩ := mem_iUnion.mp h
        exact X (mem_iUnion.mpr ⟨i,BU i I⟩)
      have G : IsOpen (⋃ i,B i)ᶜ := (isClosed_iUnion_of_finite Bc).isOpen_compl
      exact continuousAt_id.congr ((G.eventually_mem bx).mono (fun y Y=>(out y Y).symm))
  have fix (x : Q) (X : x∈K) : R x=x := by
    by_cases H : ∃ i,x∈B i
    · obtain ⟨i,I⟩ := H
      rw [one i x (BU i I)]
      exact agree i x (BU i I) (fun J=>X (mem_iUnion.mpr ⟨i,J⟩))
    · exact dite_eq_right H
  have hit (x : Q) : R x∈K := by
    intro X
    obtain ⟨i,I⟩ := mem_iUnion.mp X
    by_cases H : ∃ j,x∈B j
    · obtain ⟨j,J⟩ := H
      have XU := BU j J
      rw [one j x XU] at I
      obtain ⟨Rin,N⟩ := safe j x XU
      by_cases eq : j=i
      · subst i
        exact N I
      · exact Set.disjoint_left.mp (separate eq) Rin (BU _ (TB _ I))
    · rw [show R x=x from dite_eq_right H] at I
      exact H ⟨i,TB _ I⟩
  have eq : range R=K := subset_antisymm (by rintro _ ⟨x,rfl⟩;exact hit x)
    (fun x X=>⟨x,fix x X⟩)
  exact ⟨R,rc,fix,eq,eq ▸ (isPreconnected_range rc)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_same_finite_true_end_collars_retract_onto_original_comparison_region
