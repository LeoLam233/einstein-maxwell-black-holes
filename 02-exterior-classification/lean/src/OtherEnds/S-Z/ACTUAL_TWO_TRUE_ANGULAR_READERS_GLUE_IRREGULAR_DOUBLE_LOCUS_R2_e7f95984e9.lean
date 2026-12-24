import TOD6_OTHER_END_ACTUAL_AN_IDENTITY_OR_CLOSED_PHYSICAL_CONSTRAINT_VERIFIED_ON_ONE_SELECTED_OPEN_EXTERIOR_SIDE_HOLDS_ON_THE_CLOSURE_OF_THAT_SAME_SIDE_ON_ONE_FIXED_ORIGINAL_NEIGHBORHOOD_R3
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem two_screen_readers_of_a_selected_old_edge_paste_continuously_on_the_true_closed_sheets_if_they_read_the_same_angular_label_on_every_double_point_without_a_regular_cut_switch_locus
    {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] (A B:Set X) (ca:IsClosed A) (cb:IsClosed B)
    (cover:∀x:X,x∈A ∨ x∈B) (p q:X→Y) (cp:Continuous p) (cq:Continuous q)
    (same:∀x∈A,x∈B→p x=q x):
    ∃R:X→Y,Continuous R ∧ EqOn R p A ∧ EqOn R q B:=by
  classical
  let R:=fun x:X=>if x∈A then p x else q x
  have left(x:X)(h:x∈A):R x=p x:=by simp [R,h]
  have right(x:X)(h:x∈B):R x=q x:=by
    by_cases k:x∈A
    · exact (left x k).trans (same x k h)
    · simp [R,k]
  refine ⟨R,?_,fun x hx=>left x hx,fun x hx=>right x hx⟩
  apply continuous_iff_isClosed.mpr
  intro L closedL
  have eq:R ⁻¹' L=(A∩(p ⁻¹' L))∪(B∩(q ⁻¹' L)):=by
    ext x
    constructor
    · intro ix
      change R x∈L at ix
      rcases cover x with a|b
      · exact Or.inl ⟨a,by change p x∈L;rw [←left x a];exact ix⟩
      · exact Or.inr ⟨b,by change q x∈L;rw [←right x b];exact ix⟩
    · rintro (⟨a,ix⟩|⟨b,ix⟩)
      · change R x∈L;rw [left x a];exact ix
      · change R x∈L;rw [right x b];exact ix
  rw [eq];exact (ca.inter (closedL.preimage cp)).union (cb.inter (closedL.preimage cq))
end
end EMClassification
#print axioms EMClassification.two_screen_readers_of_a_selected_old_edge_paste_continuously_on_the_true_closed_sheets_if_they_read_the_same_angular_label_on_every_double_point_without_a_regular_cut_switch_locus
