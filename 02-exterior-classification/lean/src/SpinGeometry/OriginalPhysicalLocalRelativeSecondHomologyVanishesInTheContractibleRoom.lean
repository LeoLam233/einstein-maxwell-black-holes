import C30RSeatSpin.OriginalPhysicalRelativeExcisionActsOnTheActualMathlibSingularPair

/-! A local relative H₂ price useful in the actual three-dimensional
duality argument. An explicit real contraction of the ambient room
and simple connectivity of the actual deleted subspace suffice. The
proof fills the boundary first *inside that same subspace* and then
uses a genuine original singular homotopy on the remaining cycle. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity CategoryTheory Limits
open scoped BigOperators Topology
noncomputable section
set_option autoImplicit false

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def originalNativeVertexPush (f : C(X,Y)) : NativeVertices X→ₗ[ZMod 2] NativeVertices Y :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) f

theorem original_actual_vertex_push_is_injective_when_same_point_map_is_injective
    (f : C(X,Y)) (h : Injective f) : Injective (originalNativeVertexPush f) :=
  Finsupp.mapDomain_injective h

theorem original_true_one_boundary_pays_its_same_actual_two_endpoint_push
    (f : C(X,Y)) (z : NativeChain X 1) :
    nativeDel1 Y (nativeChainPush f 1 z)=originalNativeVertexPush f (nativeDel1 X z) := by
  have t : (nativeDel1 Y).comp (nativeChainPush f 1)=(originalNativeVertexPush f).comp (nativeDel1 X) := by
    apply Finsupp.lhom_ext
    intro p r
    have repr : Finsupp.single p r=r • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [repr,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,nativeChainPush_on_generator,nativeDel1_on_pointed_simplex,
      ContinuousMap.comp_apply,map_sub]
    simp [originalNativeVertexPush,Finsupp.mapDomain_single]
  exact LinearMap.congr_fun t z

private theorem actual_original_native_id_acts_on_the_same_chain
    (n : ℕ) (z : NativeChain X n) :
    nativeChainPush (ContinuousMap.id X) n z=z := by
  have H : nativeChainPush (ContinuousMap.id X) n=LinearMap.id := by
    apply Finsupp.lhom_ext
    intro p r
    have repr : Finsupp.single p r=r • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    rw [repr,map_smul]
    simp only [nativeChainPush_on_generator,ContinuousMap.id_comp,LinearMap.id_apply]
  rw [H,LinearMap.id_apply]

private theorem a_constant_push_of_any_original_singular_chain_is_a_multiple_of_its_same_constant_generator
    (b : X) (n : ℕ) (z : NativeChain X n) :
    ∃ r : ZMod 2,nativeChainPush (ContinuousMap.const X b) n z=
      r • nativeGenerator (ContinuousMap.const (NativeSimplex n) b) := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0,by rw [map_zero,zero_smul]⟩
  | add w z hw hz =>
    obtain ⟨r,hr⟩:=hw
    obtain ⟨s,hs⟩:=hz
    exact ⟨r+s,by rw [map_add,hr,hs,add_smul]⟩
  | single p r =>
    have repr : Finsupp.single p r=r • nativeGenerator p := by simp [nativeGenerator,Finsupp.smul_single]
    exact ⟨r,by rw [repr,map_smul,nativeChainPush_on_generator,ContinuousMap.const_comp]⟩

theorem the_actual_contraction_of_the_original_room_fills_every_real_mod_two_absolute_two_cycle
    (b : X) (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X b))
    (z : NativeChain X 2) (hz : nativeDel2 X z=0) :
    ∃ w : NativeChain X 3,nativeDel3 X w=z := by
  let g : C(X,X) := ContinuousMap.const X b
  obtain ⟨r,hr⟩:=a_constant_push_of_any_original_singular_chain_is_a_multiple_of_its_same_constant_generator b 2 z
  let c (n : ℕ) := ContinuousMap.const (NativeSimplex n) b
  have hc : nativeDel2 X (nativeGenerator (c 2))=nativeGenerator (c 1) := by
    rw [nativeDel2_on_pointed_simplex]
    simp only [c,ContinuousMap.const_comp]
    abel
  have zero : nativeChainPush g 2 z=0 := by
    have q := nativeDel2_push g z
    change nativeChainPush g 2 z=r • nativeGenerator (c 2) at hr
    rw [hr,map_smul,hc,hz,map_zero] at q
    have q' := congrArg (fun t : NativeChain X 1=>t (c 1)) q
    have nz : r=0 := by simpa [nativeGenerator,Finsupp.smul_single] using q'
    rw [hr,nz,zero_smul]
  obtain ⟨u,v,h⟩:=actual_stock_singular_chain_homotopy_reads_the_identical_original_native_two_chain_homotopy H
  refine ⟨v z,?_⟩
  have row := h z
  rw [actual_original_native_id_acts_on_the_same_chain,hz,map_zero,zero_add,zero,add_zero] at row
  exact row.symm

theorem an_actual_contractible_room_with_its_own_simply_connected_relative_subspace_has_zero_standard_singular_second_homology
    (B : Set X) [SimplyConnectedSpace B] (b : X)
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X b)) :
    IsZero (originalRelativeSingularH2 B) := by
  apply (actual_second_relative_singular_homology_vanishes_iff_its_unchanged_low_degree_native_complex_is_exact B).2
  apply (original_relative_two_exactness_iff_all_its_actual_relative_two_cycles_bound B).2
  intro z hz
  let Q : C(B,X) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨s,hs⟩:=hz
  have sclosed : nativeDel1 B s=0 := by
    apply original_actual_vertex_push_is_injective_when_same_point_map_is_injective Q Subtype.val_injective
    rw [map_zero,←original_true_one_boundary_pays_its_same_actual_two_endpoint_push]
    change nativeDel1 X (nativeSubspacePush B 1 s)=0
    rw [hs,nativeDel1_del2]
  obtain ⟨a,ha⟩:=native_mod_two_one_cycles_bound s sclosed
  let W := nativeSubspacePush B 2 a
  have Wd : nativeDel2 X W=nativeDel2 X z := by
    change nativeDel2 X (nativeChainPush Q 2 a)=nativeDel2 X z
    rw [nativeDel2_push,ha]
    exact hs
  have C : nativeDel2 X (z-W)=0 := by rw [map_sub,Wd,sub_self]
  obtain ⟨w,hw⟩:=the_actual_contraction_of_the_original_room_fills_every_real_mod_two_absolute_two_cycle b H (z-W) C
  refine ⟨w,?_⟩
  rw [hw]
  have self : z+z=0 := by
    ext p
    exact (show ∀c : ZMod 2,c+c=0 by decide) (z p)
  have L : z+(z-W)=-W := by rw [sub_eq_add_neg,←add_assoc,self,zero_add]
  rw [L]
  exact (originalChainIn B 2).neg_mem ⟨a,rfl⟩

theorem a_true_open_local_room_already_pays_the_original_pair_if_its_closed_excision_is_in_the_relative_interior
    (B Z : Set X) (closed : IsClosed Z) (within : Z⊆interior B)
    [SimplyConnectedSpace (Subtype.val ⁻¹' B : Set (Zᶜ : Set X))]
    (b : (Zᶜ : Set X))
    (H : (ContinuousMap.id (Zᶜ : Set X)).Homotopy (ContinuousMap.const (Zᶜ : Set X) b)) :
    IsZero (originalRelativeSingularH2 B) :=
  (the_same_actual_mod_two_relative_singular_second_homology_vanishes_before_excision_if_and_only_if_after_excision B Z closed within).2
    (an_actual_contractible_room_with_its_own_simply_connected_relative_subspace_has_zero_standard_singular_second_homology _ b H)

#print axioms the_actual_contraction_of_the_original_room_fills_every_real_mod_two_absolute_two_cycle
#print axioms an_actual_contractible_room_with_its_own_simply_connected_relative_subspace_has_zero_standard_singular_second_homology
#print axioms a_true_open_local_room_already_pays_the_original_pair_if_its_closed_excision_is_in_the_relative_interior
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
