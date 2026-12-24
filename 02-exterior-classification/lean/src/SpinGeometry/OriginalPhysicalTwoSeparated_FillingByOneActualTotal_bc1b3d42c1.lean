import C30RSeatSpin.OriginalPhysicalSingularVerticesFillPreciselyAtZeroTotalInTheirTrueConnectedRoom
import Mathlib.Topology.Connected.Clopen

/-! Two actual separated connected components. Vertex augmentation on
one component gives the entire relative obstruction to filling a
zero-total actual 0-chain in their union. It is read on the literal
point supports; no component symbol replaces the original singular
edge or the original chart. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped Topology
noncomputable section
set_option autoImplicit false

universe u
variable {X : Type u} [TopologicalSpace X]

def originalActualPointComponentTest (A : Set X) : NativeVertices X→ₗ[ZMod 2]ZMod 2 := by
  classical
  exact Finsupp.lsum (ZMod 2) (fun x=>LinearMap.toSpanSingleton (ZMod 2) _ (if x∈A then 1 else 0))

@[simp] theorem actual_component_test_reads_each_same_original_point_generator
    (A : Set X) (x : X) (c : ZMod 2) [Decidable (x∈A)] :
    originalActualPointComponentTest A (Finsupp.single x c)=c*(if x∈A then 1 else 0) := by
  classical
  by_cases h : x∈A <;> simp [originalActualPointComponentTest,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply,smul_eq_mul,h]

def originalActualPointComponentRestriction (A : Set X) (z : NativeVertices X) : NativeVertices X := by
  classical
  exact Finsupp.filter (fun x=>x∈A) z

theorem actual_component_test_agrees_with_augmentation_of_the_actual_restriction_to_its_points
    (A : Set X) (z : NativeVertices X) :
    originalActualPointComponentTest A z=
      originalNativeVertexAugmentation X (originalActualPointComponentRestriction A z) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,originalActualPointComponentRestriction,Finsupp.filter_zero,map_zero]
  | add v w hv hw =>
    rw [map_add,hv,hw]
    change _=originalNativeVertexAugmentation X (Finsupp.filter (fun x=>x∈A) (v+w))
    simp only [Finsupp.filter_add,map_add,originalActualPointComponentRestriction]
  | single x c =>
    rw [actual_component_test_reads_each_same_original_point_generator]
    by_cases t : x∈A
    · simp [originalActualPointComponentRestriction,Finsupp.filter_single_of_pos (fun y : X=>y∈A) t,t]
    · simp [originalActualPointComponentRestriction,Finsupp.filter_single_of_neg (fun y : X=>y∈A) t,t]

theorem one_actual_edge_living_in_a_disjoint_open_union_has_its_two_endpoints_in_the_same_physical_piece
    (A B : Set X) (Ao : IsOpen A) (Bo : IsOpen B) (sep : Disjoint A B)
    (p : C(NativeSimplex 1,X)) (pU : range p⊆A∪B) :
    p (StdSimplex.single 0)∈A ↔ p (StdSimplex.single 1)∈A := by
  let V := p ⁻¹' A
  have h : Vᶜ=p ⁻¹' B := by
    ext x
    change (p x∉A)↔p x∈B
    exact ⟨fun a=>(pU ⟨x,rfl⟩).resolve_left a,fun b a=>Set.disjoint_left.mp sep a b⟩
  have co : IsClopen V := ⟨by rw [←isOpen_compl_iff,h]; exact Bo.preimage p.continuous,
    Ao.preimage p.continuous⟩
  rcases isClopen_iff.mp co with e|e
  · change (StdSimplex.single (0 : Fin 2)∈V) ↔ StdSimplex.single (1 : Fin 2)∈V
    simp [e]
  · change (StdSimplex.single (0 : Fin 2)∈V) ↔ StdSimplex.single (1 : Fin 2)∈V
    simp [e]

theorem the_original_boundary_of_any_chain_in_the_actual_two_piece_union_has_zero_augmentation_on_each_piece
    (A B : Set X) (Ao : IsOpen A) (Bo : IsOpen B) (sep : Disjoint A B)
    (z : NativeChain X 1) (hz : z∈originalChainIn (A∪B) 1) :
    originalActualPointComponentTest A (nativeDel1 X z)=0 := by
  obtain ⟨w,rfl⟩:=hz
  let i : C(Set.Elem (A∪B),X) := ⟨Subtype.val,continuous_subtype_val⟩
  have h : ((originalActualPointComponentTest A).comp (nativeDel1 X)).comp (nativeChainPush i 1)=0 := by
    apply Finsupp.lhom_ext
    intro s r
    have repr : Finsupp.single s r=r • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
    rw [repr,map_smul]
    simp only [LinearMap.comp_apply,LinearMap.zero_apply,nativeChainPush_on_generator,nativeDel1_on_pointed_simplex,map_sub]
    classical
    rw [actual_component_test_reads_each_same_original_point_generator,
      actual_component_test_reads_each_same_original_point_generator,one_mul,one_mul]
    have same := one_actual_edge_living_in_a_disjoint_open_union_has_its_two_endpoints_in_the_same_physical_piece A B Ao Bo sep
      (i.comp s) (fun y hy=>by
        obtain ⟨t,ht⟩:=hy
        rw [←ht]
        exact (s t).property)
    by_cases left : (i.comp s) (StdSimplex.single 0)∈A
    · rw [if_pos (same.mp left),if_pos left,sub_self,smul_zero]
    · have right : (i.comp s) (StdSimplex.single 1)∉A := fun x=>left (same.mpr x)
      rw [if_neg right,if_neg left,sub_self,smul_zero]
  exact LinearMap.congr_fun h w

theorem genuine_zero_total_vertices_in_two_separated_path_connected_pieces_fill_there_iff_one_actual_piece_total_is_zero
    (A B : Set X) (Ao : IsOpen A) (Bo : IsOpen B) (sep : Disjoint A B)
    [PathConnectedSpace A] [PathConnectedSpace B]
    (z : NativeVertices X) (loc : ∀x∈z.support,x∈A∪B) (zero : originalNativeVertexAugmentation X z=0) :
    (∃ w∈originalChainIn (A∪B) 1,nativeDel1 X w=z) ↔ originalActualPointComponentTest A z=0 := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact the_original_boundary_of_any_chain_in_the_actual_two_piece_union_has_zero_augmentation_on_each_piece
      A B Ao Bo sep w hw
  · intro h
    classical
    let u := originalActualPointComponentRestriction A z
    let v : NativeVertices X := Finsupp.filter (fun x=>x∉A) z
    have add : u+v=z := Finsupp.filter_add_filter_not z (fun x=>x∈A)
    have hu : originalNativeVertexAugmentation X u=0 :=
      (actual_component_test_agrees_with_augmentation_of_the_actual_restriction_to_its_points A z).symm.trans h
    have hv : originalNativeVertexAugmentation X v=0 := by
      have eq := congrArg (originalNativeVertexAugmentation X) add
      rw [map_add,hu,zero_add,zero] at eq
      exact eq
    have su (x : X) (hx : x∈u.support) : x∈A := by
      change x∈(Finsupp.filter (fun x=>x∈A) z).support at hx
      rw [Finsupp.support_filter] at hx
      exact (Finset.mem_filter.mp hx).2
    have sv (x : X) (hx : x∈v.support) : x∈B := by
      change x∈(Finsupp.filter (fun x=>x∉A) z).support at hx
      rw [Finsupp.support_filter] at hx
      obtain ⟨hx₀,hn⟩:=Finset.mem_filter.mp hx
      exact (loc x hx₀).resolve_left hn
    obtain ⟨c,hc,dc⟩:=an_actual_vertex_chain_inside_one_path_connected_subspace_fills_in_that_same_subspace_if_its_own_total_is_zero
      A u su hu
    obtain ⟨d,hd,dd⟩:=an_actual_vertex_chain_inside_one_path_connected_subspace_fills_in_that_same_subspace_if_its_own_total_is_zero
      B v sv hv
    exact ⟨c+d,(originalChainIn (A∪B) 1).add_mem (original_chain_inside_mono subset_union_left hc)
      (original_chain_inside_mono subset_union_right hd),by rw [map_add,dc,dd,add]⟩

#print axioms the_original_boundary_of_any_chain_in_the_actual_two_piece_union_has_zero_augmentation_on_each_piece
#print axioms genuine_zero_total_vertices_in_two_separated_path_connected_pieces_fill_there_iff_one_actual_piece_total_is_zero
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
