import C30RSeatSpin.OriginalPhysicalSimplyConnectedTwoRoomsIdentifyTrueFirstClassesByTheirOverlapVertices
import C30RSeatSpin.OriginalPhysicalTwoSeparatedComponentsDetectTheirTrueVertexFillingByOneActualTotal

/-! Actual singular computation of H₁ when two simply connected
original rooms have two separated path-connected overlap components.
The nonzero class is a genuine sum of actual native one-chains.
This will be specialized to the two physical stereographic windows
of the original angular circle. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped Topology
noncomputable section
set_option autoImplicit false

universe u
variable {X : Type u} [TopologicalSpace X]

private theorem trueOriginalCircleSumTwice {S : Type u} (x : S→₀ ZMod 2) : x+x=0 := by
  ext s
  change x s+x s=0
  exact (show ∀b : ZMod 2,b+b=0 by decide) _

structure OriginalFirstCycleGenerator (X : Type u) [TopologicalSpace X] where
  cycle : NativeChain X 1
  closed : nativeDel1 X cycle=0
  nonzero : ¬ ∃ w : NativeChain X 2,nativeDel2 X w=cycle
  spans : ∀z : NativeChain X 1,nativeDel1 X z=0 →
    ∃ (a : ZMod 2) (w : NativeChain X 2),z=a • cycle+nativeDel2 X w

theorem the_two_actual_simply_connected_rooms_with_two_real_overlap_pieces_pay_one_nonzero_generator_of_all_true_first_classes
    (U V A B : Set X) (Uo : IsOpen U) (Vo : IsOpen V) (Ao : IsOpen A) (Bo : IsOpen B)
    (cover : U∪V=univ) (overlap : A∪B=U∩V) (sep : Disjoint A B)
    [SimplyConnectedSpace U] [SimplyConnectedSpace V] [PathConnectedSpace A] [PathConnectedSpace B] :
    Nonempty (OriginalFirstCycleGenerator X) := by
  classical
  let p : A := Classical.choice inferInstance
  let q : B := Classical.choice inferInstance
  let w₀ : NativeVertices X := Finsupp.single p.val 1+Finsupp.single q.val 1
  have pA : p.val∈A := p.property
  have qB : q.val∈B := q.property
  have qA : q.val∉A := fun t=>Set.disjoint_left.mp sep t qB
  have wp : ∀x∈w₀.support,x∈U∩V := by
    intro x hx
    rw [←overlap]
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx|hx
    · have e : x=p.val := by by_contra t; exact (Finsupp.mem_support_iff.mp hx) (Finsupp.single_eq_of_ne t)
      exact Or.inl (e.symm ▸ pA)
    · have e : x=q.val := by by_contra t; exact (Finsupp.mem_support_iff.mp hx) (Finsupp.single_eq_of_ne t)
      exact Or.inr (e.symm ▸ qB)
  have aug₀ : originalNativeVertexAugmentation X w₀=0 := by
    dsimp only [w₀]
    rw [map_add,original_native_vertex_augmentation_at_one_genuine_point,
      original_native_vertex_augmentation_at_one_genuine_point]
    decide
  have count₀ : originalActualPointComponentTest A w₀=1 := by
    dsimp only [w₀]
    rw [map_add,actual_component_test_reads_each_same_original_point_generator,
      actual_component_test_reads_each_same_original_point_generator,if_pos pA,if_neg qA]
    decide
  obtain ⟨u₀,hu₀,v₀,hv₀,du₀,dv₀,closed₀⟩:=
    every_actual_zero_total_overlap_vertex_chain_is_the_residue_of_one_true_two_room_first_cycle U V w₀ wp aug₀
  let C := u₀+v₀
  refine ⟨⟨C,closed₀,?_,?_⟩⟩
  · intro c
    obtain ⟨k,hk,kbd⟩:=(a_first_cycle_on_two_true_simply_connected_rooms_bounds_exactly_when_its_real_overlap_vertex_residue_fills
      U V Uo Vo cover u₀ v₀ hu₀ hv₀ closed₀).1 c
    rw [du₀] at kbd
    rw [←overlap] at hk
    have z := (genuine_zero_total_vertices_in_two_separated_path_connected_pieces_fill_there_iff_one_actual_piece_total_is_zero
      A B Ao Bo sep w₀ (fun x h=>overlap.symm ▸ wp x h) aug₀).1 ⟨k,hk,kbd⟩
    rw [count₀] at z
    exact absurd z (by decide)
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
    obtain ⟨s,hs,closed,ws,eq⟩:=every_actual_original_one_cycle_has_a_genuine_small_representative_with_its_same_full_two_filling
      Rooms ro rc z hz
    obtain ⟨u,hu,v,hv,join⟩:=original_small_singular_chain_in_two_rooms_splits_as_two_actual_subspace_chains
      U V s hs
    have joinClosed : nativeDel1 X (u+v)=0 := by rw [join,closed]
    obtain ⟨w,hw,hw₀,du,dv⟩:=an_original_first_cycle_written_in_two_actual_rooms_has_its_true_overlap_vertex_residue_of_zero_total
      U V u v hu hv joinClosed
    let a := originalActualPointComponentTest A w
    let u' := u+a • u₀
    let v' := v+a • v₀
    have hu' : u'∈originalChainIn U 1 := (originalChainIn U 1).add_mem hu ((originalChainIn U 1).smul_mem a hu₀)
    have hv' : v'∈originalChainIn V 1 := (originalChainIn V 1).add_mem hv ((originalChainIn V 1).smul_mem a hv₀)
    have ud : nativeDel1 X u'=w+a • w₀ := by dsimp only [u']; rw [map_add,map_smul,du,du₀]
    have vd : nativeDel1 X v'=w+a • w₀ := by dsimp only [v']; rw [map_add,map_smul,dv,dv₀]
    have Z : nativeDel1 X (u'+v')=0 := by rw [map_add,ud,vd,trueOriginalCircleSumTwice]
    have loc : ∀x∈(w+a • w₀).support,x∈A∪B := by
      intro x hx
      rw [overlap]
      rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx|hx
      · exact hw x hx
      · exact wp x (Finsupp.support_smul hx)
    have zero : originalNativeVertexAugmentation X (w+a • w₀)=0 := by rw [map_add,map_smul,hw₀,aug₀,smul_zero,zero_add]
    have val : originalActualPointComponentTest A (w+a • w₀)=0 := by
      rw [map_add,map_smul,count₀,smul_eq_mul,mul_one]
      exact (show ∀d : ZMod 2,d+d=0 by decide) a
    obtain ⟨k,hk,kbd⟩:=(genuine_zero_total_vertices_in_two_separated_path_connected_pieces_fill_there_iff_one_actual_piece_total_is_zero
      A B Ao Bo sep _ loc zero).2 val
    have hk' : k∈originalChainIn (U∩V) 1 := overlap ▸ hk
    obtain ⟨t,ht⟩:=(a_first_cycle_on_two_true_simply_connected_rooms_bounds_exactly_when_its_real_overlap_vertex_residue_fills
      U V Uo Vo cover u' v' hu' hv' Z).2 ⟨k,hk',kbd.trans ud.symm⟩
    have sum : u'+v'=s+a • C := by
      dsimp only [u',v',C]
      rw [smul_add,←join]
      ac_rfl
    rw [sum] at ht
    refine ⟨a,t+ws,?_⟩
    rw [map_add,ht,eq]
    calc
      _=(s+nativeDel2 X ws)+(a • C+a • C) := by rw [trueOriginalCircleSumTwice,add_zero]
      _=_ := by ac_rfl

#print axioms the_two_actual_simply_connected_rooms_with_two_real_overlap_pieces_pay_one_nonzero_generator_of_all_true_first_classes
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
