import C30RSeatSpin.OriginalPhysicalSingularSmallChainsAlsoCarryTheTrueFirstClasses
import C30RSeatSpin.OriginalPhysicalSingularVerticesFillPreciselyAtZeroTotalInTheirTrueConnectedRoom
import C30RSeatSpin.OriginalPhysicalContractibleTwoRoomsIdentifyTheTrueSecondClassesWithTheirIntersectionFirstClasses

/-! The ordinary connecting operation for H₁ over two actual simply
connected rooms. The residue consists of genuine point generators
in the overlap. A first class is zero exactly when those point
generators bound in the actual intersection. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped BigOperators Topology
noncomputable section
set_option autoImplicit false

universe u
variable {X : Type u} [TopologicalSpace X]

private theorem genuineNativePairSelfAdd {S : Type u} (c : S→₀ ZMod 2) : c+c=0 := by
  ext s
  change c s+c s=0
  exact (show ∀v : ZMod 2,v+v=0 by decide) _

private theorem genuineNativePairEqualOfAddZero {S : Type u} {a b : S→₀ ZMod 2} (e : a+b=0) :
    a=b := add_right_cancel (e.trans (genuineNativePairSelfAdd b).symm)

theorem the_actual_vertex_boundary_of_an_original_chain_in_a_subspace_is_supported_in_that_same_subspace
    (U : Set X) (z : NativeChain X 1) (h : z∈originalChainIn U 1) :
    ∀x∈(nativeDel1 X z).support,x∈U := by
  obtain ⟨r,hr⟩:=h
  apply (genuine_vertex_support_is_the_exact_original_subspace_push U _).1
  refine ⟨nativeDel1 U r,?_⟩
  rw [←original_true_one_boundary_pays_its_same_actual_two_endpoint_push]
  change nativeDel1 X (nativeSubspacePush U 1 r)=nativeDel1 X z
  rw [hr]

theorem an_original_first_cycle_written_in_two_actual_rooms_has_its_true_overlap_vertex_residue_of_zero_total
    (U V : Set X) (u v : NativeChain X 1) (hu : u∈originalChainIn U 1) (hv : v∈originalChainIn V 1)
    (closed : nativeDel1 X (u+v)=0) :
    ∃ w : NativeVertices X,(∀x∈w.support,x∈U∩V) ∧ originalNativeVertexAugmentation X w=0 ∧
      nativeDel1 X u=w ∧ nativeDel1 X v=w := by
  have e : nativeDel1 X u=nativeDel1 X v := genuineNativePairEqualOfAddZero (by rw [←map_add,closed])
  have a := the_actual_vertex_boundary_of_an_original_chain_in_a_subspace_is_supported_in_that_same_subspace U u hu
  have b := the_actual_vertex_boundary_of_an_original_chain_in_a_subspace_is_supported_in_that_same_subspace V v hv
  rw [←e] at b
  exact ⟨nativeDel1 X u,fun x hx=>⟨a x hx,b x hx⟩,
    the_original_native_vertex_augmentation_of_a_real_one_boundary_is_zero u,rfl,e.symm⟩

theorem a_first_cycle_on_two_true_simply_connected_rooms_bounds_exactly_when_its_real_overlap_vertex_residue_fills
    (U V : Set X) (Uo : IsOpen U) (Vo : IsOpen V) (cover : U∪V=univ)
    [SimplyConnectedSpace U] [SimplyConnectedSpace V]
    (u v : NativeChain X 1) (hu : u∈originalChainIn U 1) (hv : v∈originalChainIn V 1)
    (z : nativeDel1 X (u+v)=0) :
    (∃ w : NativeChain X 2,nativeDel2 X w=u+v) ↔
      ∃ k∈originalChainIn (U∩V) 1,nativeDel1 X k=nativeDel1 X u := by
  have equalD : nativeDel1 X u=nativeDel1 X v := genuineNativePairEqualOfAddZero (by rw [←map_add,z])
  constructor
  · rintro ⟨w,hw⟩
    let Rooms := originalTwoPhysicalRooms U V
    have ro (i : Bool) : IsOpen (Rooms i) := by
      cases i
      · exact Uo
      · exact Vo
    have rc (x : X) : ∃i,x∈Rooms i := by
      have hit : x∈U∪V := by rw [cover]; exact mem_univ _
      rcases hit with h|h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    have small : u+v∈originalSmallSingularChains Rooms 1 :=
      (originalSmallSingularChains Rooms 1).add_mem
        (the_actual_singular_chain_in_one_true_room_is_a_small_chain_for_any_cover_containing_that_room Rooms false u hu)
        (the_actual_singular_chain_in_one_true_room_is_a_small_chain_for_any_cover_containing_that_room Rooms true v hv)
    obtain ⟨w',hsmall,hbd⟩:=an_original_small_one_chain_that_bounds_has_a_genuine_small_original_two_filling
      Rooms ro rc (u+v) small w hw
    obtain ⟨c,hc,d,hd,h⟩:=original_small_singular_chain_in_two_rooms_splits_as_two_actual_subspace_chains
      U V w' hsmall
    have eq : nativeDel2 X c+nativeDel2 X d=u+v := by rw [←map_add,h,hbd]
    have e : u+nativeDel2 X c=v+nativeDel2 X d := by
      apply genuineNativePairEqualOfAddZero
      calc
        _=(u+v)+(nativeDel2 X c+nativeDel2 X d) := by ac_rfl
        _=0 := by rw [eq,genuineNativePairSelfAdd]
    have lu := (originalChainIn U 1).add_mem hu (original_two_boundary_keeps_any_actual_subspace hc)
    have lv := (originalChainIn V 1).add_mem hv (original_two_boundary_keeps_any_actual_subspace hd)
    exact ⟨u+nativeDel2 X c,original_chain_inside_both lu (e.symm ▸ lv),
      by rw [map_add,nativeDel1_del2,add_zero]⟩
  · rintro ⟨k,hk,hbd⟩
    have ku := original_chain_inside_mono (inter_subset_left : U∩V⊆U) hk
    have kv := original_chain_inside_mono (inter_subset_right : U∩V⊆V) hk
    have uz : nativeDel1 X (u+k)=0 := by rw [map_add,hbd,genuineNativePairSelfAdd]
    have vz : nativeDel1 X (v+k)=0 := by rw [map_add,hbd,equalD,genuineNativePairSelfAdd]
    obtain ⟨c,_,hc⟩:=each_actual_one_cycle_in_a_simply_connected_subspace_bounds_in_the_same_true_subspace
      U _ ((originalChainIn U 1).add_mem hu ku) uz
    obtain ⟨d,_,hd⟩:=each_actual_one_cycle_in_a_simply_connected_subspace_bounds_in_the_same_true_subspace
      V _ ((originalChainIn V 1).add_mem hv kv) vz
    refine ⟨c+d,?_⟩
    rw [map_add,hc,hd]
    calc
      _=(u+v)+(k+k) := by ac_rfl
      _=_ := by rw [genuineNativePairSelfAdd,add_zero]

theorem every_actual_zero_total_overlap_vertex_chain_is_the_residue_of_one_true_two_room_first_cycle
    (U V : Set X) [PathConnectedSpace U] [PathConnectedSpace V]
    (w : NativeVertices X) (hw : ∀x∈w.support,x∈U∩V) (zero : originalNativeVertexAugmentation X w=0) :
    ∃u∈originalChainIn U 1,∃v∈originalChainIn V 1,
      nativeDel1 X u=w ∧ nativeDel1 X v=w ∧ nativeDel1 X (u+v)=0 := by
  obtain ⟨u,hu,du⟩:=an_actual_vertex_chain_inside_one_path_connected_subspace_fills_in_that_same_subspace_if_its_own_total_is_zero
    U w (fun x hx=>(hw x hx).1) zero
  obtain ⟨v,hv,dv⟩:=an_actual_vertex_chain_inside_one_path_connected_subspace_fills_in_that_same_subspace_if_its_own_total_is_zero
    V w (fun x hx=>(hw x hx).2) zero
  exact ⟨u,hu,v,hv,du,dv,by rw [map_add,du,dv,genuineNativePairSelfAdd]⟩

#print axioms a_first_cycle_on_two_true_simply_connected_rooms_bounds_exactly_when_its_real_overlap_vertex_residue_fills
#print axioms every_actual_zero_total_overlap_vertex_chain_is_the_residue_of_one_true_two_room_first_cycle
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
