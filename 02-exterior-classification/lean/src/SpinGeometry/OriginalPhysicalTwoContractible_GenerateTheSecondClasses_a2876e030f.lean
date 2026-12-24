import C30RSeatSpin.OriginalPhysicalTwoOpenRoomsAndTwoActualOverlapPiecesPayOneGenuineFirstClassGenerator

/-! Degree-two orientation precursor on a genuine two-chart sphere.
One physical first generator on the intersection, with no specified
representative off it, produces a genuine absolute two generator.
The proof fills the same actual intersection chain in the two rooms
and uses the previous actual small-chain equivalence. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped Topology
noncomputable section
set_option autoImplicit false

universe u
variable {X : Type u} [TopologicalSpace X]

structure OriginalSecondCycleGenerator (X : Type u) [TopologicalSpace X] where
  cycle : NativeChain X 2
  closed : nativeDel2 X cycle=0
  nonzero : ¬ ∃ w : NativeChain X 3,nativeDel3 X w=cycle
  spans : ∀z : NativeChain X 2,nativeDel2 X z=0 →
    ∃ (a : ZMod 2) (w : NativeChain X 3),z=a • cycle+nativeDel3 X w

private theorem originalActualCycleDoubleZero {n : ℕ} (z : NativeChain X n) : z+z=0 := by
  ext s
  change z s+z s=0
  exact (show ∀r : ZMod 2,r+r=0 by decide) _

theorem one_true_intersection_first_cycle_generator_of_two_actual_contractible_rooms_gives_one_genuine_second_cycle_generator
    (U V : Set X) (Uo : IsOpen U) (Vo : IsOpen V) (cover : U∪V=univ)
    (p : U) (hU : (ContinuousMap.id U).Homotopy (ContinuousMap.const U p))
    (q : V) (hV : (ContinuousMap.id V).Homotopy (ContinuousMap.const V q))
    (R : OriginalFirstCycleGenerator (Set.Elem (U∩V))) :
    Nonempty (OriginalSecondCycleGenerator X) := by
  let W := U∩V
  let inc : C(W,X) := ⟨Subtype.val,continuous_subtype_val⟩
  have intU : ContractibleSpace U := (contractible_iff_id_nullhomotopic U).2 ⟨p,⟨hU⟩⟩
  have intV : ContractibleSpace V := (contractible_iff_id_nullhomotopic V).2 ⟨q,⟨hV⟩⟩
  letI : ContractibleSpace U := intU
  letI : ContractibleSpace V := intV
  letI : SimplyConnectedSpace U := inferInstance
  letI : SimplyConnectedSpace V := inferInstance
  let c₀ := nativeSubspacePush W 1 R.cycle
  have closed₀ : nativeDel1 X c₀=0 := by
    change nativeDel1 X (nativeChainPush inc 1 R.cycle)=0
    rw [original_true_one_boundary_pays_its_same_actual_two_endpoint_push,R.closed,map_zero]
  obtain ⟨u₀,hu₀,v₀,hv₀,du₀,dv₀,dZ₀⟩:=every_real_intersection_one_cycle_is_the_genuine_residue_of_one_actual_two_room_two_cycle
    U V c₀ ⟨R.cycle,rfl⟩ closed₀
  let Z₀ := u₀+v₀
  refine ⟨⟨Z₀,dZ₀,?_,?_⟩⟩
  · intro h
    obtain ⟨c,hc,hcbd⟩:=(for_two_actual_contractible_rooms_their_true_two_cycle_bounds_exactly_when_its_same_intersection_residue_fills
      U V Uo Vo cover p hU q hV u₀ v₀ hu₀ hv₀ dZ₀).1 h
    obtain ⟨w,hw⟩:=hc
    refine R.nonzero ⟨w,nativeChainPush_injective inc Subtype.val_injective 1 ?_⟩
    rw [←nativeDel2_push]
    change nativeDel2 X (nativeSubspacePush W 2 w)=c₀
    rw [hw,hcbd,du₀]
  · intro z hz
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
    obtain ⟨s,hs,closed,ws,eq⟩:=every_actual_original_two_cycle_is_homologous_to_a_true_small_cycle_of_the_same_cover
      Rooms ro rc z hz
    obtain ⟨u,hu,v,hv,join⟩:=original_small_singular_chain_in_two_rooms_splits_as_two_actual_subspace_chains
      U V s hs
    have joinClosed : nativeDel2 X (u+v)=0 := by rw [join,closed]
    obtain ⟨c,hc,hc₀,du,dv⟩:=the_true_small_two_cycle_over_two_rooms_has_one_actual_intersection_one_cycle
      U V u v hu hv joinClosed
    obtain ⟨r,hr⟩:=hc
    have r₀ : nativeDel1 W r=0 := by
      apply original_actual_vertex_push_is_injective_when_same_point_map_is_injective inc Subtype.val_injective
      rw [map_zero,←original_true_one_boundary_pays_its_same_actual_two_endpoint_push]
      change nativeDel1 X (nativeSubspacePush W 1 r)=0
      rw [hr,hc₀]
    obtain ⟨a,t,ht⟩:=R.spans r r₀
    let w := nativeSubspacePush W 2 t
    have H : c=a • c₀+nativeDel2 X w := by
      change c=a • nativeChainPush inc 1 R.cycle+nativeDel2 X (nativeChainPush inc 2 t)
      rw [nativeDel2_push,←map_smul,←map_add,←ht]
      exact hr.symm
    let u' := u+a • u₀
    let v' := v+a • v₀
    have hu' : u'∈originalChainIn U 2 := (originalChainIn U 2).add_mem hu ((originalChainIn U 2).smul_mem a hu₀)
    have hv' : v'∈originalChainIn V 2 := (originalChainIn V 2).add_mem hv ((originalChainIn V 2).smul_mem a hv₀)
    have du' : nativeDel2 X u'=nativeDel2 X w := by
      change nativeDel2 X (u+a • u₀)=_
      rw [map_add,map_smul,du,du₀,H]
      calc
        _=(a • c₀+a • c₀)+nativeDel2 X w := by ac_rfl
        _=_ := by rw [originalActualCycleDoubleZero,zero_add]
    have dv' : nativeDel2 X v'=nativeDel2 X w := by
      change nativeDel2 X (v+a • v₀)=_
      rw [map_add,map_smul,dv,dv₀,H]
      calc
        _=(a • c₀+a • c₀)+nativeDel2 X w := by ac_rfl
        _=_ := by rw [originalActualCycleDoubleZero,zero_add]
    have z' : nativeDel2 X (u'+v')=0 := by rw [map_add,du',dv',originalActualCycleDoubleZero]
    obtain ⟨M,hm⟩:=(for_two_actual_contractible_rooms_their_true_two_cycle_bounds_exactly_when_its_same_intersection_residue_fills
      U V Uo Vo cover p hU q hV u' v' hu' hv' z').2 ⟨w,⟨t,rfl⟩,du'.symm⟩
    have sum : u'+v'=s+a • Z₀ := by
      dsimp only [u',v',Z₀]
      rw [smul_add,←join]
      ac_rfl
    rw [sum] at hm
    refine ⟨a,M+ws,?_⟩
    rw [map_add,hm,eq]
    calc
      _=(s+nativeDel3 X ws)+(a • Z₀+a • Z₀) := by rw [originalActualCycleDoubleZero,add_zero]
      _=_ := by ac_rfl

#print axioms one_true_intersection_first_cycle_generator_of_two_actual_contractible_rooms_gives_one_genuine_second_cycle_generator
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
