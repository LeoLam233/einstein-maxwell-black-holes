import C30RSeatSpin.OriginalPhysicalSingularBoundariesAndContractionsInEveryActualPositiveDegree
import C30RSeatSpin.OriginalPhysicalTwoContractibleChartsAndOneTrueIntersectionFirstClassGenerateTheSecondClasses

/-! The actual long-exact connecting map at the only local orientation
group needed in C30R.  A contractible room relative to its own subspace
has a third generator exactly obtained by filling the given genuine
second generator inside that room, never by postulating a local cycle. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function
open scoped Topology
noncomputable section
set_option autoImplicit false

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

structure OriginalRelativeThirdGenerator (B : Set X) where
  cycle : NativeChain X 3
  closed : nativeDel3 X cycle ∈ originalChainIn B 2
  nonzero : ¬∃ w : NativeChain X 4,
    cycle+originalStandardDegreeBoundary X 3 w∈originalChainIn B 3
  spans : ∀ z : NativeChain X 3,nativeDel3 X z∈originalChainIn B 2 →
    ∃ (a : ZMod 2) (w : NativeChain X 4),
      z+a • cycle+originalStandardDegreeBoundary X 3 w∈originalChainIn B 3

theorem every_actual_two_successive_degree_four_to_two_boundary_is_zero (w : NativeChain X 4) :
    nativeDel3 X (originalStandardDegreeBoundary X 3 w)=0 := by
  rw [←original_standard_degree_boundary_three_is_the_same_native_boundary]
  exact original_standard_degree_two_successive_boundaries_are_zero 2 w

private theorem originalLocalOrientationDoubleZero {n : ℕ} (z : NativeChain X n) : z+z=0 := by
  ext p
  exact (show ∀ c : ZMod 2,c+c=0 by decide) _

theorem the_actual_subspaces_top_second_cycle_pays_the_same_contractible_rooms_genuine_relative_third_generator
    (B : Set X) (p : X)
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X p))
    (S : OriginalSecondCycleGenerator B) :
    ∃ G : OriginalRelativeThirdGenerator B,nativeDel3 X G.cycle=nativeSubspacePush B 2 S.cycle := by
  let J : C(B,X) := ⟨Subtype.val,continuous_subtype_val⟩
  have inj : ∀ n,Injective (nativeChainPush J n) := fun n=>
    nativeChainPush_injective J Subtype.val_injective n
  let C := nativeChainPush J 2 S.cycle
  have Cclosed : nativeDel2 X C=0 := by
    dsimp only [C]
    rw [nativeDel2_push,S.closed,map_zero]
  obtain ⟨Z,dZ⟩:=the_actual_contraction_of_the_original_room_fills_every_real_mod_two_absolute_two_cycle p H C Cclosed
  refine ⟨⟨Z,⟨S.cycle,dZ.symm⟩,?_,?_⟩,dZ⟩
  · rintro ⟨w,t,ht⟩
    refine S.nonzero ⟨t,inj 2 ?_⟩
    rw [←nativeDel3_push]
    change nativeDel3 X (nativeSubspacePush B 3 t)=C
    rw [ht,map_add,every_actual_two_successive_degree_four_to_two_boundary_is_zero,add_zero,dZ]
  · intro z hz
    obtain ⟨s,hs⟩:=hz
    have sz : nativeDel2 B s=0 := by
      apply inj 1
      rw [map_zero,←nativeDel2_push]
      change nativeDel2 X (nativeSubspacePush B 2 s)=0
      rw [hs,nativeDel2_del3]
    obtain ⟨a,t,st⟩:=S.spans s sz
    let T := nativeChainPush J 3 t
    have zprice : nativeDel3 X z=a • C+nativeDel3 X T := by
      rw [←hs,st]
      change nativeChainPush J 2 (a • S.cycle+nativeDel3 B t)
        =a • nativeChainPush J 2 S.cycle+nativeDel3 X (nativeChainPush J 3 t)
      rw [map_add,map_smul,←nativeDel3_push]
    let U := z+a • Z+T
    have Uclosed : nativeDel3 X U=0 := by
      change nativeDel3 X (z+a • Z+T)=0
      rw [map_add,map_add,map_smul,dZ,zprice]
      calc
        _=(a • C+a • C)+(nativeDel3 X T+nativeDel3 X T) := by ac_rfl
        _=0 := by rw [originalLocalOrientationDoubleZero,originalLocalOrientationDoubleZero,zero_add]
    obtain ⟨v,hv⟩:=the_actual_contraction_of_the_original_room_fills_every_real_mod_two_absolute_three_cycle p H U Uclosed
    refine ⟨a,v,?_⟩
    rw [hv]
    have W : z+a • Z+U=T := by
      change z+a • Z+(z+a • Z+T)=T
      rw [←add_assoc,originalLocalOrientationDoubleZero,zero_add]
    rw [W]
    exact ⟨t,rfl⟩

#print axioms every_actual_two_successive_degree_four_to_two_boundary_is_zero
#print axioms the_actual_subspaces_top_second_cycle_pays_the_same_contractible_rooms_genuine_relative_third_generator
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
