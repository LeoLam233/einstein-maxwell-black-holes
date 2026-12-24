import C30RSeatSpin.OriginalPhysicalContractibleTwoRoomsIdentifyTheTrueSecondClassesWithTheirIntersectionFirstClasses
import integration_tod3.SpinActualObstructionCoboundary

/-! Exact mod-two gluing on the double: the two actual enlarged halves
overlap in the real signed collars. A one-cycle of that overlap is filled
on that very overlap. Thus any global two-cycle is homologous to the sum
of two cycles supported in the individual half rooms. In this algebraic
step neither half is contracted and no angular smooth sphere is chosen. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function
open scoped Topology
noncomputable section
set_option autoImplicit false

universe u
variable {X : Type u} [TopologicalSpace X]

private theorem same_double_native_chain_twice_zero {n : ℕ} (z : NativeChain X n) :
    z+z=0 := by
  ext s
  change z s+z s=0
  exact (show ∀t : ZMod 2,t+t=0 by decide) _

theorem every_true_two_cycle_of_the_double_splits_into_cycles_in_its_two_actual_open_rooms_once_the_same_overlap_one_cycles_fill
    (U V : Set X) (uo : IsOpen U) (vo : IsOpen V) (all : U∪V=univ)
    (overlap : ∀ w∈originalChainIn (U∩V) 1,nativeDel1 X w=0→
      ∃ k∈originalChainIn (U∩V) 2,nativeDel2 X k=w)
    (z : NativeChain X 2) (closed : nativeDel2 X z=0) :
    ∃ a∈originalChainIn U 2,∃ b∈originalChainIn V 2,
      nativeDel2 X a=0 ∧ nativeDel2 X b=0 ∧
      ∃ c : NativeChain X 3,z=(a+b)+nativeDel3 X c := by
  let R := originalTwoPhysicalRooms U V
  have openR (i : Bool) : IsOpen (R i) := by
    cases i
    · exact uo
    · exact vo
  have hit (x : X) : ∃ i,x∈R i := by
    have hx : x∈U∪V := all.symm ▸ mem_univ x
    rcases hx with ux|vx
    · exact ⟨false,ux⟩
    · exact ⟨true,vx⟩
  obtain ⟨s,hs,sc,c,hc⟩ :=
    every_actual_original_two_cycle_is_homologous_to_a_true_small_cycle_of_the_same_cover R openR hit z closed
  obtain ⟨u,hu,v,hv,sum⟩ :=
    original_small_singular_chain_in_two_rooms_splits_as_two_actual_subspace_chains U V s hs
  obtain ⟨w,hw,dw,wu,wv⟩ :=
    the_true_small_two_cycle_over_two_rooms_has_one_actual_intersection_one_cycle U V u v hu hv (sum.symm ▸ sc)
  obtain ⟨k,hk,kw⟩ := overlap w hw dw
  have kU := original_chain_inside_mono (inter_subset_left : U∩V⊆U) hk
  have kV := original_chain_inside_mono (inter_subset_right : U∩V⊆V) hk
  have uclosed : nativeDel2 X (u+k)=0 := by rw [map_add,wu,kw,same_double_native_chain_twice_zero]
  have vclosed : nativeDel2 X (v+k)=0 := by rw [map_add,wv,kw,same_double_native_chain_twice_zero]
  have paired : (u+k)+(v+k)=s := by
    calc
      _=(u+v)+(k+k) := by ac_rfl
      _=s := by rw [same_double_native_chain_twice_zero,add_zero,sum]
  exact ⟨u+k,(originalChainIn U 2).add_mem hu kU,v+k,(originalChainIn V 2).add_mem hv kV,
    uclosed,vclosed,c,(show z=((u+k)+(v+k))+nativeDel3 X c by rwa [paired])⟩

theorem one_actual_global_mod_two_spin_obstruction_is_a_coboundary_when_the_two_open_half_lifts_annul_their_cycles_and_the_genuine_overlap_one_cycles_fill
    (U V : Set X) (uo : IsOpen U) (vo : IsOpen V) (all : U∪V=univ)
    (overlap : ∀ w∈originalChainIn (U∩V) 1,nativeDel1 X w=0→
      ∃ k∈originalChainIn (U∩V) 2,nativeDel2 X k=w)
    (φ : NativeChain X 2→ₗ[ZMod 2]ZMod 2)
    (cocycle : ∀c,φ (nativeDel3 X c)=0)
    (zeroU : ∀a∈originalChainIn U 2,nativeDel2 X a=0→φ a=0)
    (zeroV : ∀b∈originalChainIn V 2,nativeDel2 X b=0→φ b=0) :
    ∃ β : NativeChain X 1→ₗ[ZMod 2]ZMod 2,β.comp (nativeDel2 X)=φ := by
  apply linear_functional_coboundary_of_kills_cycles (nativeDel2 X) φ
  intro z hz
  rw [LinearMap.mem_ker] at hz ⊢
  obtain ⟨a,ha,b,hb,az,bz,c,read⟩ :=
    every_true_two_cycle_of_the_double_splits_into_cycles_in_its_two_actual_open_rooms_once_the_same_overlap_one_cycles_fill
      U V uo vo all overlap z hz
  rw [read,map_add,map_add,zeroU a ha az,zeroV b hb bz,cocycle,zero_add,add_zero]

#print axioms every_true_two_cycle_of_the_double_splits_into_cycles_in_its_two_actual_open_rooms_once_the_same_overlap_one_cycles_fill
#print axioms one_actual_global_mod_two_spin_obstruction_is_a_coboundary_when_the_two_open_half_lifts_annul_their_cycles_and_the_genuine_overlap_one_cycles_fill
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
