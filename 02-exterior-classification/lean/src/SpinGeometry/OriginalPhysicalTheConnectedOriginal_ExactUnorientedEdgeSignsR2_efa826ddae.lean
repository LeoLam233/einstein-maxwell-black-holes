import C30RSeatSpin.OriginalPhysicalTheSameNativeAngularModTwoFillingsMakeEverySimplicialEdgeSignAnActualVertexCoboundaryR3

/-! Connectedness of the actual carrier gives connectedness of the
active original vertex graph. Its genuine unoriented edge values
have the same mod-two coboundary calculation as the physical open stars. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Function Topology
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace ActualOriginalAngularFiniteSimplicialRealization
variable {L X : Type*} [TopologicalSpace X]
variable (R : ActualOriginalAngularFiniteSimplicialRealization L X)

abbrev ActiveVertex := {i : L // ({i}:Set L)∈R.complex}

def actualOriginalPrimalEdge (i j : R.ActiveVertex) : Prop :=
  ({i.val,j.val}:Set L)∈R.complex

theorem the_same_physical_connected_angle_has_connected_true_active_vertex_graph
    [PreconnectedSpace X] (u v : R.ActiveVertex) :
    Relation.EqvGen R.actualOriginalPrimalEdge u v := by
  classical
  let reached : Set R.ActiveVertex := {w | Relation.EqvGen R.actualOriginalPrimalEdge u w}
  let A := ⋃ i∈reached,R.actualOpenStar i.val
  let B := ⋃ i∈reachedᶜ,R.actualOpenStar i.val
  have ao : IsOpen A := isOpen_iUnion (fun i=>isOpen_iUnion (fun _=>R.actual_open_star_is_open i.val))
  have bo : IsOpen B := isOpen_iUnion (fun i=>isOpen_iUnion (fun _=>R.actual_open_star_is_open i.val))
  have dis : Disjoint A B := Set.disjoint_left.mpr (by
    intro x xa xb
    obtain ⟨i,hi⟩ := mem_iUnion.mp xa
    obtain ⟨route,atI⟩ := mem_iUnion.mp hi
    obtain ⟨j,hj⟩ := mem_iUnion.mp xb
    obtain ⟨none,atJ⟩ := mem_iUnion.mp hj
    have edge : R.actualOriginalPrimalEdge i j :=
      R.the_labels_positive_at_a_single_actual_original_point_are_all_on_one_true_recorded_face
        x {i.val,j.val} (by
          intro k hk
          have choose : k=i.val ∨ k=j.val := hk
          exact choose.elim (fun h=>h.symm ▸ atI) (fun h=>h.symm ▸ atJ))
    exact none (Relation.EqvGen.trans _ _ _ route (Relation.EqvGen.rel _ _ edge)))
  have covered : (univ : Set X)⊆A∪B := by
    intro x _
    obtain ⟨i,hx⟩ := R.every_actual_original_angular_point_belongs_to_a_true_positive_label_open_star x
    have active : ({i}:Set L)∈R.complex :=
      R.the_labels_positive_at_a_single_actual_original_point_are_all_on_one_true_recorded_face
        x {i} (fun _ ht=>(mem_singleton_iff.mp ht).symm ▸ hx)
    let k : R.ActiveVertex := ⟨i,active⟩
    by_cases known : k∈reached
    · exact Or.inl (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨known,hx⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨known,hx⟩⟩)
  let q := R.actualPhysicallyNamedVertex u.val u.property
  have atU : q∈R.actualOpenStar u.val := by
    change 0<(R.sameCarrier q).val u.val
    rw [R.exact_original_vertex_weight,actualNativeWireCoordinateUnit_self]
    exact zero_lt_one
  have good : (univ : Set X)⊆A :=
    isPreconnected_univ.subset_left_of_subset_union ao bo dis covered
      ⟨q,mem_univ _,mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨Relation.EqvGen.refl u,atU⟩⟩⟩
  let y := R.actualPhysicallyNamedVertex v.val v.property
  obtain ⟨j,hj⟩ := mem_iUnion.mp (good (mem_univ y))
  obtain ⟨reachedJ,star⟩ := mem_iUnion.mp hj
  have eq : j=v := by
    apply Subtype.ext
    by_contra different
    have positive : 0<(R.sameCarrier y).val j.val := star
    rw [R.exact_original_vertex_weight,actualNativeWireCoordinateUnit_of_ne different] at positive
    exact lt_irrefl _ positive
  exact eq ▸ reachedJ

abbrev RealUnorientedEdge :=
  {e : Set L // e∈R.complex ∧ ∃ i j : L,i≠j ∧ e={i,j}}

def actualReadUnorientedEdgeSign (g : R.RealUnorientedEdge→ZMod 2) (i j : L) : ZMod 2 := by
  classical
  exact if h : i≠j ∧ ({i,j}:Set L)∈R.complex then g ⟨{i,j},h.2,i,j,h.1,rfl⟩ else 0

theorem real_unoriented_edge_sign_is_zero_on_a_repeated_vertex
    (g : R.RealUnorientedEdge→ZMod 2) (i : L) :
    R.actualReadUnorientedEdgeSign g i i=0 := by
  classical
  simp [actualReadUnorientedEdgeSign]

theorem real_unoriented_edge_sign_is_exactly_the_same_on_both_orders_of_the_same_actual_pair
    (g : R.RealUnorientedEdge→ZMod 2) (i j : L) :
    R.actualReadUnorientedEdgeSign g i j=R.actualReadUnorientedEdgeSign g j i := by
  classical
  by_cases h : i=j
  · subst j
    rfl
  have same : ({i,j}:Set L)={j,i} := by
    ext x
    change (x=i ∨ x=j)↔(x=j ∨ x=i)
    exact or_comm
  by_cases mem : ({i,j}:Set L)∈R.complex
  · have rev : ({j,i}:Set L)∈R.complex := same ▸ mem
    have revh : j≠i := fun e=>h e.symm
    simp only [actualReadUnorientedEdgeSign,dif_pos (And.intro h mem),dif_pos (And.intro revh rev)]
    exact congrArg g (Subtype.ext same)
  · have rev : ({j,i}:Set L)∉R.complex := fun contra=>mem (same.symm ▸ contra)
    have a : ¬ (i≠j ∧ ({i,j}:Set L)∈R.complex) := fun z=>mem z.2
    have b : ¬ (j≠i ∧ ({j,i}:Set L)∈R.complex) := fun z=>rev z.2
    simp only [actualReadUnorientedEdgeSign,dif_neg a,dif_neg b]

theorem the_same_original_mod_two_filling_makes_each_closed_unoriented_physical_edge_cochain_a_vertex_difference
    [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    (filled : ∀ z : NativeChain X 1,nativeDel1 X z=0→∃v : NativeChain X 2,nativeDel2 X v=z)
    (g : R.RealUnorientedEdge→ZMod 2)
    (closed : ∀ i j k : L,i≠j→j≠k→i≠k→({i,j,k}:Set L)∈R.complex→
      R.actualReadUnorientedEdgeSign g i j+R.actualReadUnorientedEdgeSign g j k=
        R.actualReadUnorientedEdgeSign g i k) :
    ∃ a : L→ZMod 2,∀ (e : R.RealUnorientedEdge) (i j : L),e.val={i,j}→a j-a i=g e := by
  classical
  let s := R.actualReadUnorientedEdgeSign g
  have diagonal (i : L) : s i i=0 := R.real_unoriented_edge_sign_is_zero_on_a_repeated_vertex g i
  have reversed (i j : L) : s i j=s j i :=
    R.real_unoriented_edge_sign_is_exactly_the_same_on_both_orders_of_the_same_actual_pair g i j
  have tri (i j k : L) (h : ({i,j,k}:Set L)∈R.complex) : s i j+s j k=s i k := by
    by_cases ij : i=j
    · subst j
      rw [diagonal,zero_add]
    by_cases jk : j=k
    · subst k
      rw [diagonal,add_zero]
    by_cases ik : i=k
    · subst k
      have zeroTwo : (2:ZMod 2)=0 := by decide
      rw [diagonal,←reversed i j,←two_mul,zeroTwo,zero_mul]
    · exact closed i j k ij jk ik h
  obtain ⟨a,values⟩ := R.the_same_actual_mod_two_angular_fillings_make_every_simplicial_edge_sign_a_true_vertex_coboundary
    filled s (fun i _=>diagonal i) tri
  refine ⟨a,?_⟩
  intro e i j pairs
  have actual : ({i,j}:Set L)∈R.complex := pairs ▸ e.property.1
  have ne : i≠j := by
    intro h
    subst j
    obtain ⟨v,w,d,h⟩ := e.property.2
    have pv : v∈e.val := h.symm ▸ (show v∈({v,w}:Set L) from Or.inl rfl)
    have pw : w∈e.val := h.symm ▸ (show w∈({v,w}:Set L) from Or.inr (mem_singleton _))
    rw [pairs] at pv pw
    have ev : v=i := by simpa using pv
    have ew : w=i := by simpa using pw
    exact d (ev.trans ew.symm)
  have ee : (⟨{i,j},actual,i,j,ne,rfl⟩ : R.RealUnorientedEdge)=e := Subtype.ext pairs.symm
  have h : s i j=g e := by
    change R.actualReadUnorientedEdgeSign g i j=g e
    simp only [actualReadUnorientedEdgeSign,dif_pos (And.intro ne actual),ee]
  exact (values i j actual).trans h

end ActualOriginalAngularFiniteSimplicialRealization

#print axioms ActualOriginalAngularFiniteSimplicialRealization.the_same_physical_connected_angle_has_connected_true_active_vertex_graph
#print axioms ActualOriginalAngularFiniteSimplicialRealization.the_same_original_mod_two_filling_makes_each_closed_unoriented_physical_edge_cochain_a_vertex_difference
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
