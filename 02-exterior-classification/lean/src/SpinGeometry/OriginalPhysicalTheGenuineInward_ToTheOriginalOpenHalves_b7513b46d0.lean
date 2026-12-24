import C30RSeatSpin.OriginalPhysicalTheTwoActualOpenHalvesAndTheirOwnCollarOneCycleFillingsPayTheWholeDoubleSpinCoboundary
import C30RSeatSpin.OriginalPhysicalSingularCochainRespectsTheOriginalCollarDeformation
import C30RSeatSpin.OriginalPhysicalCutSpheresEraseTheActualSingularSpinObstructionOnceTheirOwnRelativeGroupVanishes

/-! The same doubled obstruction is evaluated on actual singular
2-cycles. Widening an original open half through its own finite face does
not require a new Spin bundle or a tangent map on the pushing
homotopy. The genuine singular prism transfers the old vanishing
directly, with the overlap corrected by its own physical one-cycles. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function
open EMClassification.Tod3.SpinClifford
open scoped Topology
noncomputable section
set_option autoImplicit false

universe u
variable {X : Type u} [TopologicalSpace X]

theorem the_actual_inward_push_homotopy_transfers_the_same_closed_double_obstruction_on_every_cycle_to_its_true_open_half
    (U W : Set X) (push : C(U,W))
    (H : (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X)).Homotopy
      ((⟨Subtype.val,continuous_subtype_val⟩ : C(W,X)).comp push))
    (φ : NativeChain X 2→ₗ[ZMod 2]ZMod 2)
    (boundary : ∀c,φ (nativeDel3 X c)=0)
    (old : ∀z∈originalChainIn W 2,nativeDel2 X z=0→φ z=0)
    (z : NativeChain X 2) (inU : z∈originalChainIn U 2) (closed : nativeDel2 X z=0) :
    φ z=0 := by
  obtain ⟨c,cz⟩ := inU
  let iu : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let iw : C(W,X) := ⟨Subtype.val,continuous_subtype_val⟩
  have cclosed : nativeDel2 U c=0 := by
    apply nativeChainPush_injective iu Subtype.val_injective 1
    rw [map_zero,←nativeDel2_push]
    change nativeDel2 X (nativeSubspacePush U 2 c)=0
    rw [cz,closed]
  let f := iw.comp push
  have target : nativeChainPush f 2 c∈originalChainIn W 2 := by
    refine ⟨nativeChainPush push 2 c,?_⟩
    change nativeChainPush iw 2 (nativeChainPush push 2 c)=nativeChainPush (iw.comp push) 2 c
    rw [actual_native_singular_chain_push_preserves_the_identical_continuous_composition,LinearMap.comp_apply]
  have targetC : nativeDel2 X (nativeChainPush f 2 c)=0 := by
    rw [nativeDel2_push,cclosed,map_zero]
  obtain ⟨K,L,read⟩ := actual_stock_singular_chain_homotopy_reads_the_identical_original_native_two_chain_homotopy H
  have applyRead := read c
  change nativeSubspacePush U 2 c=K (nativeDel2 U c)+nativeDel3 X (L c)+nativeChainPush f 2 c at applyRead
  rw [cz,cclosed,map_zero,zero_add] at applyRead
  rw [applyRead,map_add,boundary,old _ target targetC,zero_add]

theorem the_one_physical_double_cocycle_is_exact_using_the_same_strict_half_vanishing_and_their_genuine_inward_pushes
    (U V P N : Set X) (uo : IsOpen U) (vo : IsOpen V) (all : U∪V=univ)
    (pushP : C(U,P)) (pushN : C(V,N))
    (Hp : (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X)).Homotopy
      ((⟨Subtype.val,continuous_subtype_val⟩ : C(P,X)).comp pushP))
    (Hn : (⟨Subtype.val,continuous_subtype_val⟩ : C(V,X)).Homotopy
      ((⟨Subtype.val,continuous_subtype_val⟩ : C(N,X)).comp pushN))
    (overlap : ∀ w∈originalChainIn (U∩V) 1,nativeDel1 X w=0→
      ∃ k∈originalChainIn (U∩V) 2,nativeDel2 X k=w)
    (φ : NativeChain X 2→ₗ[ZMod 2]ZMod 2) (closed : ∀c,φ (nativeDel3 X c)=0)
    (oldP : ∀ z∈originalChainIn P 2,nativeDel2 X z=0→φ z=0)
    (oldN : ∀ z∈originalChainIn N 2,nativeDel2 X z=0→φ z=0) :
    ∃ β : NativeChain X 1→ₗ[ZMod 2]ZMod 2,β.comp (nativeDel2 X)=φ :=
  one_actual_global_mod_two_spin_obstruction_is_a_coboundary_when_the_two_open_half_lifts_annul_their_cycles_and_the_genuine_overlap_one_cycles_fill
    U V uo vo all overlap φ closed
    (the_actual_inward_push_homotopy_transfers_the_same_closed_double_obstruction_on_every_cycle_to_its_true_open_half U P pushP Hp φ closed oldP)
    (the_actual_inward_push_homotopy_transfers_the_same_closed_double_obstruction_on_every_cycle_to_its_true_open_half V N pushN Hn φ closed oldN)

#print axioms the_actual_inward_push_homotopy_transfers_the_same_closed_double_obstruction_on_every_cycle_to_its_true_open_half
#print axioms the_one_physical_double_cocycle_is_exact_using_the_same_strict_half_vanishing_and_their_genuine_inward_pushes
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
