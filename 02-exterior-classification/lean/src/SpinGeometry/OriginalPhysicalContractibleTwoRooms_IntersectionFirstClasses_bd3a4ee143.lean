import C30RSeatSpin.OriginalPhysicalTwoRoomRelativeChainsHaveTheirActualMayerVietorisOverlap

/-! The ordinary connecting operation for H₂ over two true
contractible rooms, in terms of the actual finite singular chains.
A real two-cycle is null exactly when its real intersection one-cycle
fills in the same intersection. Conversely every actual intersection
one-cycle occurs. This is the cycle-level part of the local
three-dimensional orientation calculation. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity CategoryTheory Limits
open scoped BigOperators Topology
noncomputable section
set_option autoImplicit false

universe u v
variable {X : Type u} [TopologicalSpace X]

private theorem trueRoomChainDoubleZero {n : ℕ} (x : NativeChain X n) : x+x=0 := by
  ext s
  change x s+x s=0
  exact (show ∀r : ZMod 2,r+r=0 by decide) _

private theorem trueRoomChainEqualWhenSumZero {n : ℕ} {x y : NativeChain X n} (e : x+y=0) : x=y :=
  add_right_cancel (e.trans (trueRoomChainDoubleZero y).symm)

theorem the_actual_singular_chain_in_one_true_room_is_a_small_chain_for_any_cover_containing_that_room
    {I : Type v} (V : I→Set X) (i : I) {n : ℕ} (z : NativeChain X n)
    (hz : z∈originalChainIn (V i) n) :
    z∈originalSmallSingularChains V n := by
  have t : originalSmallSingularChains (fun _ : Unit=>V i) n≤originalSmallSingularChains V n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,⟨_,hs⟩,rfl⟩
    exact Submodule.subset_span ⟨s,⟨i,hs⟩,rfl⟩
  exact t ((original_singular_chain_inside_is_small_on_its_own_single_subspace z).1 hz)

theorem an_absolute_two_cycle_in_an_actual_contractible_open_room_bounds_in_that_same_room
    (U : Set X) (b : U) (H : (ContinuousMap.id U).Homotopy (ContinuousMap.const U b))
    (z : NativeChain X 2) (loc : z∈originalChainIn U 2) (closed : nativeDel2 X z=0) :
    ∃ w∈originalChainIn U 3,nativeDel3 X w=z := by
  obtain ⟨v,hv⟩:=loc
  let inc : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  have zero : nativeDel2 U v=0 := by
    apply nativeChainPush_injective inc Subtype.val_injective 1
    rw [map_zero,←nativeDel2_push]
    change nativeDel2 X (nativeSubspacePush U 2 v)=0
    rw [hv,closed]
  obtain ⟨w,hw⟩:=the_actual_contraction_of_the_original_room_fills_every_real_mod_two_absolute_two_cycle b H v zero
  refine ⟨nativeSubspacePush U 3 w,⟨w,rfl⟩,?_⟩
  change nativeDel3 X (nativeChainPush inc 3 w)=z
  rw [nativeDel3_push,hw]
  exact hv

theorem each_actual_one_cycle_in_a_simply_connected_subspace_bounds_in_the_same_true_subspace
    (U : Set X) [SimplyConnectedSpace U] (z : NativeChain X 1)
    (loc : z∈originalChainIn U 1) (closed : nativeDel1 X z=0) :
    ∃ w∈originalChainIn U 2,nativeDel2 X w=z := by
  obtain ⟨v,hv⟩:=loc
  let inc : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  have zero : nativeDel1 U v=0 := by
    apply original_actual_vertex_push_is_injective_when_same_point_map_is_injective inc Subtype.val_injective
    rw [map_zero,←original_true_one_boundary_pays_its_same_actual_two_endpoint_push]
    change nativeDel1 X (nativeSubspacePush U 1 v)=0
    rw [hv,closed]
  obtain ⟨w,hw⟩:=native_mod_two_one_cycles_bound v zero
  refine ⟨nativeSubspacePush U 2 w,⟨w,rfl⟩,?_⟩
  change nativeDel2 X (nativeChainPush inc 2 w)=z
  rw [nativeDel2_push,hw]
  exact hv

theorem the_true_small_two_cycle_over_two_rooms_has_one_actual_intersection_one_cycle
    (U V : Set X) (u v : NativeChain X 2)
    (hu : u∈originalChainIn U 2) (hv : v∈originalChainIn V 2) (z : nativeDel2 X (u+v)=0) :
    ∃ w∈originalChainIn (U∩V) 1,nativeDel1 X w=0 ∧ nativeDel2 X u=w ∧ nativeDel2 X v=w := by
  have e : nativeDel2 X u=nativeDel2 X v := trueRoomChainEqualWhenSumZero (by rw [←map_add,z])
  have lu := original_two_boundary_keeps_any_actual_subspace hu
  have lv := original_two_boundary_keeps_any_actual_subspace hv
  refine ⟨nativeDel2 X u,original_chain_inside_both lu (e.symm ▸ lv),nativeDel1_del2 u,rfl,e.symm⟩

theorem for_two_actual_contractible_rooms_their_true_two_cycle_bounds_exactly_when_its_same_intersection_residue_fills
    (U V : Set X) (Uo : IsOpen U) (Vo : IsOpen V) (cover : U∪V=univ)
    (bU : U) (HU : (ContinuousMap.id U).Homotopy (ContinuousMap.const U bU))
    (bV : V) (HV : (ContinuousMap.id V).Homotopy (ContinuousMap.const V bV))
    (u v : NativeChain X 2) (hu : u∈originalChainIn U 2) (hv : v∈originalChainIn V 2)
    (z : nativeDel2 X (u+v)=0) :
    (∃ w : NativeChain X 3,nativeDel3 X w=u+v) ↔
      ∃ k∈originalChainIn (U∩V) 2,nativeDel2 X k=nativeDel2 X u := by
  have equalD : nativeDel2 X u=nativeDel2 X v := trueRoomChainEqualWhenSumZero (by rw [←map_add,z])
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
    have small : u+v∈originalSmallSingularChains Rooms 2 :=
      (originalSmallSingularChains Rooms 2).add_mem
        (the_actual_singular_chain_in_one_true_room_is_a_small_chain_for_any_cover_containing_that_room Rooms false u hu)
        (the_actual_singular_chain_in_one_true_room_is_a_small_chain_for_any_cover_containing_that_room Rooms true v hv)
    obtain ⟨w',hsmall,hbd⟩:=an_original_small_two_chain_that_bounds_is_already_the_boundary_of_one_true_small_three_chain
      Rooms ro rc (u+v) small w hw
    obtain ⟨c,hc,d,hd,h⟩:=original_small_singular_chain_in_two_rooms_splits_as_two_actual_subspace_chains
      U V w' hsmall
    have eq : nativeDel3 X c+nativeDel3 X d=u+v := by rw [←map_add,h,hbd]
    have r : u+nativeDel3 X c=v+nativeDel3 X d := by
      apply trueRoomChainEqualWhenSumZero
      calc
        _=(u+v)+(nativeDel3 X c+nativeDel3 X d) := by ac_rfl
        _=0 := by rw [eq,trueRoomChainDoubleZero]
    have lu := (originalChainIn U 2).add_mem hu (original_three_boundary_keeps_any_actual_subspace hc)
    have lv := (originalChainIn V 2).add_mem hv (original_three_boundary_keeps_any_actual_subspace hd)
    exact ⟨u+nativeDel3 X c,original_chain_inside_both lu (r.symm ▸ lv),
      by rw [map_add,nativeDel2_del3,add_zero]⟩
  · rintro ⟨k,hk,hbd⟩
    have ku := original_chain_inside_mono (inter_subset_left : U∩V⊆U) hk
    have kv := original_chain_inside_mono (inter_subset_right : U∩V⊆V) hk
    have uz : nativeDel2 X (u+k)=0 := by rw [map_add,hbd,trueRoomChainDoubleZero]
    have vz : nativeDel2 X (v+k)=0 := by rw [map_add,hbd,equalD,trueRoomChainDoubleZero]
    obtain ⟨c,_,hc⟩:=an_absolute_two_cycle_in_an_actual_contractible_open_room_bounds_in_that_same_room
      U bU HU _ ((originalChainIn U 2).add_mem hu ku) uz
    obtain ⟨d,_,hd⟩:=an_absolute_two_cycle_in_an_actual_contractible_open_room_bounds_in_that_same_room
      V bV HV _ ((originalChainIn V 2).add_mem hv kv) vz
    refine ⟨c+d,?_⟩
    rw [map_add,hc,hd]
    calc
      _=(u+v)+(k+k) := by ac_rfl
      _=_ := by rw [trueRoomChainDoubleZero,add_zero]

theorem every_real_intersection_one_cycle_is_the_genuine_residue_of_one_actual_two_room_two_cycle
    (U V : Set X) [SimplyConnectedSpace U] [SimplyConnectedSpace V]
    (w : NativeChain X 1) (hw : w∈originalChainIn (U∩V) 1) (closed : nativeDel1 X w=0) :
    ∃u∈originalChainIn U 2,∃v∈originalChainIn V 2,
      nativeDel2 X u=w ∧ nativeDel2 X v=w ∧ nativeDel2 X (u+v)=0 := by
  obtain ⟨u,hu,Uu⟩:=each_actual_one_cycle_in_a_simply_connected_subspace_bounds_in_the_same_true_subspace
    U w (original_chain_inside_mono inter_subset_left hw) closed
  obtain ⟨v,hv,Vv⟩:=each_actual_one_cycle_in_a_simply_connected_subspace_bounds_in_the_same_true_subspace
    V w (original_chain_inside_mono inter_subset_right hw) closed
  exact ⟨u,hu,v,hv,Uu,Vv,by rw [map_add,Uu,Vv,trueRoomChainDoubleZero]⟩

#print axioms for_two_actual_contractible_rooms_their_true_two_cycle_bounds_exactly_when_its_same_intersection_residue_fills
#print axioms every_real_intersection_one_cycle_is_the_genuine_residue_of_one_actual_two_room_two_cycle
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
