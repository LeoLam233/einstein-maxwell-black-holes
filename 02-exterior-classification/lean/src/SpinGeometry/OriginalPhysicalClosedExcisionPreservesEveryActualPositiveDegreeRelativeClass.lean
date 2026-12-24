import C30RSeatSpin.OriginalPhysicalSameGenuineSubdivisionHasSmallChainsOnAnyActualOpenCoverInAllDegrees
import C30RSeatSpin.OriginalPhysicalSameGenuineSubdivisionHomotopyActsInEveryPositiveDegree
import C30RSeatSpin.OriginalPhysicalSmallSingularChainsSplitIntoTheirTrueSubspaces

/-! Genuine relative excision on the unchanged original singular chains
in every positive degree. In degree three the fourth boundary is
required: a representative is not called an orientation generator
until its nonbounding and spanning statements are transported through
the actual closed-excision subset. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped BigOperators Topology
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

private theorem originalActualExcisionDoubleZero {n : ℕ} (z : NativeChain X n) : z+z=0 := by
  ext p
  exact (show ∀ c : ZMod 2,c+c=0 by decide) _

def originalActualRelativeDegreeCycle (B : Set X) (n : ℕ) (z : NativeChain X (n+1)) : Prop :=
  originalStandardDegreeBoundary X n z∈originalChainIn B n

def originalActualRelativeDegreeNull (B : Set X) (n : ℕ) (z : NativeChain X (n+1)) : Prop :=
  ∃ w : NativeChain X (n+2),z+originalStandardDegreeBoundary X (n+1) w∈originalChainIn B (n+1)

theorem original_genuine_boundary_stays_in_its_original_subspace
    (B : Set X) (n : ℕ) (z : NativeChain X (n+1)) (hz : z∈originalChainIn B (n+1)) :
    originalStandardDegreeBoundary X n z∈originalChainIn B n := by
  obtain ⟨s,rfl⟩:=hz
  exact ⟨originalStandardDegreeBoundary B n s,
    (original_standard_degree_boundary_pushes_each_same_real_face
      (⟨Subtype.val,continuous_subtype_val⟩ : C(B,X)) n s).symm⟩

private theorem actual_degree_binary_cover_can_excise_the_closed_original_subspace
    (B Z : Set X) (closed : IsClosed Z) (within : Z⊆interior B) :
    (∀i,IsOpen (originalTwoPhysicalRooms Zᶜ (interior B) i)) ∧
      ∀x,∃i,x∈originalTwoPhysicalRooms Zᶜ (interior B) i := by
  constructor
  · intro i
    cases i with
    | false => exact closed.isOpen_compl
    | true => exact isOpen_interior
  · intro x
    by_cases h : x∈Z
    · exact ⟨true,within h⟩
    · exact ⟨false,h⟩

theorem every_actual_relative_positive_degree_class_has_a_genuine_representative_away_from_each_excisable_closed_subspace
    (B Z : Set X) (closed : IsClosed Z) (within : Z⊆interior B)
    (n : ℕ) (z : NativeChain X (n+1)) (hz : originalActualRelativeDegreeCycle B n z) :
    ∃ s : NativeChain (Zᶜ : Set X) (n+1), originalActualRelativeDegreeCycle (Subtype.val ⁻¹' B) n s ∧
      ∃ h : NativeChain X (n+2),
        z+nativeSubspacePush (Zᶜ : Set X) (n+1) s+(originalStandardDegreeBoundary X (n+1)) h∈originalChainIn B (n+1) := by
  let U := Zᶜ
  let V := interior B
  obtain ⟨opened,cover⟩:=actual_degree_binary_cover_can_excise_the_closed_original_subspace B Z closed within
  obtain ⟨k,hk⟩:=every_finite_original_mod_two_singular_chain_of_any_degree_subdivides_small_on_the_actual_open_cover
    (originalTwoPhysicalRooms U V) opened cover z
  let z' := originalGenuineSubdivisionIterate X (n+1) k z
  obtain ⟨u,hu,v,hv,h⟩:=original_small_singular_chain_in_two_rooms_splits_as_two_actual_subspace_chains
    U V z' (hk k le_rfl)
  obtain ⟨s,rfl⟩:=hu
  change (originalStandardDegreeBoundary X n) z∈originalChainIn B n at hz
  have dz' : (originalStandardDegreeBoundary X n) z'∈originalChainIn B n := by
    dsimp only [z']
    rw [every_iterated_actual_subdivision_preserves_the_same_genuine_boundary]
    exact original_singular_subdivision_keeps_any_actual_subspace k _ hz
  have vb : v∈originalChainIn B (n+1) := original_chain_inside_mono interior_subset hv
  have vbd := original_genuine_boundary_stays_in_its_original_subspace B n v vb
  have sd : (originalStandardDegreeBoundary X n) (nativeSubspacePush U (n+1) s)=(originalStandardDegreeBoundary X n) z'+(originalStandardDegreeBoundary X n) v := by
    let r := originalStandardDegreeBoundary X n (nativeSubspacePush U (n+1) s)
    let t := originalStandardDegreeBoundary X n v
    have H := congrArg (originalStandardDegreeBoundary X n) h
    rw [map_add] at H
    change r+t=originalStandardDegreeBoundary X n z' at H
    change r=originalStandardDegreeBoundary X n z'+t
    calc
      r=r+(t+t) := by rw [originalActualExcisionDoubleZero,add_zero]
      _=(r+t)+t := (add_assoc r t t).symm
      _=_ := congrArg (fun y : NativeChain X n=>y+t) H
  have ds : originalActualRelativeDegreeCycle (Subtype.val ⁻¹' B) n s := by
    apply original_subspace_membership_descends_into_the_same_true_open_subspace U B
    change nativeSubspacePush U n ((originalStandardDegreeBoundary U n) s)∈originalChainIn B n
    change nativeChainPush (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X)) n ((originalStandardDegreeBoundary U n) s)∈_
    rw [←original_standard_degree_boundary_pushes_each_same_real_face (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X)) n s]
    change (originalStandardDegreeBoundary X n) (nativeSubspacePush U (n+1) s)∈_
    rw [sd]
    exact (originalChainIn B n).add_mem dz' vbd
  let w := originalNativeIteratedSubdivisionHomotopy X (n+1) k z
  let b := originalNativeIteratedSubdivisionHomotopy X n k ((originalStandardDegreeBoundary X n) z)
  have hb : b∈originalChainIn B (n+1) := original_singular_subdivision_homotopy_keeps_any_actual_subspace k _ hz
  have wbd : (originalStandardDegreeBoundary X (n+1)) w=z+z'+b :=
    every_iterated_actual_subdivision_homotopy_has_the_exact_genuine_boundary n k z
  refine ⟨s,ds,w,?_⟩
  change z+nativeSubspacePush U (n+1) s+(originalStandardDegreeBoundary X (n+1)) w∈originalChainIn B (n+1)
  rw [wbd,←h]
  have compat : z+nativeSubspacePush U (n+1) s+(z+(nativeSubspacePush U (n+1) s+v)+b)=v+b := by
    calc
      _=(z+z)+(nativeSubspacePush U (n+1) s+nativeSubspacePush U (n+1) s)+(v+b) := by ac_rfl
      _=_ := by rw [originalActualExcisionDoubleZero,originalActualExcisionDoubleZero,zero_add,zero_add]
  rw [compat]
  exact (originalChainIn B (n+1)).add_mem vb hb

theorem an_actual_relative_positive_degree_cycle_bounds_in_the_excision_subspace_if_and_only_if_it_bounds_in_the_original_pair
    (B Z : Set X) (closed : IsClosed Z) (within : Z⊆interior B)
    (n : ℕ) (s : NativeChain (Zᶜ : Set X) (n+1)) (hs : originalActualRelativeDegreeCycle (Subtype.val ⁻¹' B) n s) :
    originalActualRelativeDegreeNull (Subtype.val ⁻¹' B) n s ↔ originalActualRelativeDegreeNull B n (nativeSubspacePush (Zᶜ : Set X) (n+1) s) := by
  let U := Zᶜ
  let V := interior B
  let z := nativeSubspacePush U (n+1) s
  let i : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨nativeSubspacePush U (n+2) w,?_⟩
    have h := original_subspace_membership_ascends_into_the_same_ambient_space U B _ hw
    change nativeChainPush i (n+1) (s+(originalStandardDegreeBoundary U (n+1)) w)∈originalChainIn B (n+1) at h
    rw [map_add,←original_standard_degree_boundary_pushes_each_same_real_face i (n+1) w] at h
    exact h
  · rintro ⟨w,hw⟩
    change z+(originalStandardDegreeBoundary X (n+1)) w∈originalChainIn B (n+1) at hw
    have hz : (originalStandardDegreeBoundary X n) z∈originalChainIn B n := by
      change (originalStandardDegreeBoundary X n) (nativeChainPush i (n+1) s)∈originalChainIn B n
      rw [original_standard_degree_boundary_pushes_each_same_real_face]
      exact original_subspace_membership_ascends_into_the_same_ambient_space U B _ hs
    obtain ⟨opened,cover⟩:=actual_degree_binary_cover_can_excise_the_closed_original_subspace B Z closed within
    obtain ⟨k,hk⟩:=every_finite_original_mod_two_singular_chain_of_any_degree_subdivides_small_on_the_actual_open_cover
      (originalTwoPhysicalRooms U V) opened cover w
    let w' := originalGenuineSubdivisionIterate X (n+2) k w
    let z' := originalGenuineSubdivisionIterate X (n+1) k z
    obtain ⟨u,hu,v,hv,h⟩:=original_small_singular_chain_in_two_rooms_splits_as_two_actual_subspace_chains
      U V w' (hk k le_rfl)
    let H := originalNativeIteratedSubdivisionHomotopy X (n+1) k z
    let b := originalNativeIteratedSubdivisionHomotopy X n k ((originalStandardDegreeBoundary X n) z)
    have hb : b∈originalChainIn B (n+1) := original_singular_subdivision_homotopy_keeps_any_actual_subspace k _ hz
    have HU : H∈originalChainIn U (n+2) :=
      original_singular_subdivision_homotopy_keeps_any_actual_subspace k _ ⟨s,rfl⟩
    have wbd : (originalStandardDegreeBoundary X (n+1)) H=z+z'+b :=
      every_iterated_actual_subdivision_homotopy_has_the_exact_genuine_boundary n k z
    have vb : (originalStandardDegreeBoundary X (n+1)) v∈originalChainIn B (n+1) :=
      original_genuine_boundary_stays_in_its_original_subspace B (n+1) v (original_chain_inside_mono interior_subset hv)
    have surplus : z'+(originalStandardDegreeBoundary X (n+1)) w'∈originalChainIn B (n+1) := by
      have h' := original_singular_subdivision_keeps_any_actual_subspace k _ hw
      rw [map_add,←every_iterated_actual_subdivision_preserves_the_same_genuine_boundary] at h'
      exact h'
    have clip : z'+(originalStandardDegreeBoundary X (n+1)) u∈originalChainIn B (n+1) := by
      have e : z'+(originalStandardDegreeBoundary X (n+1)) u=(z'+(originalStandardDegreeBoundary X (n+1)) w')+(originalStandardDegreeBoundary X (n+1)) v := by
        rw [←h,map_add]
        symm
        calc
          _=(z'+(originalStandardDegreeBoundary X (n+1)) u)+((originalStandardDegreeBoundary X (n+1)) v+(originalStandardDegreeBoundary X (n+1)) v) := by ac_rfl
          _=_ := by rw [originalActualExcisionDoubleZero,add_zero]
      rw [e]
      exact (originalChainIn B (n+1)).add_mem surplus vb
    have lift : u+H∈originalChainIn U (n+2) := (originalChainIn U (n+2)).add_mem hu HU
    obtain ⟨c,hc⟩:=lift
    refine ⟨c,original_subspace_membership_descends_into_the_same_true_open_subspace U B _ ?_⟩
    change nativeChainPush i (n+1) (s+(originalStandardDegreeBoundary U (n+1)) c)∈originalChainIn B (n+1)
    rw [map_add,←original_standard_degree_boundary_pushes_each_same_real_face i (n+1) c]
    change z+(originalStandardDegreeBoundary X (n+1)) (nativeSubspacePush U (n+2) c)∈_
    rw [hc,map_add,wbd]
    have e : z+((originalStandardDegreeBoundary X (n+1)) u+(z+z'+b))=(z'+(originalStandardDegreeBoundary X (n+1)) u)+b := by
      calc
        _=(z+z)+((z'+(originalStandardDegreeBoundary X (n+1)) u)+b) := by ac_rfl
        _=_ := by rw [originalActualExcisionDoubleZero,zero_add]
    rw [e]
    exact (originalChainIn B (n+1)).add_mem clip hb

#print axioms every_actual_relative_positive_degree_class_has_a_genuine_representative_away_from_each_excisable_closed_subspace
#print axioms an_actual_relative_positive_degree_cycle_bounds_in_the_excision_subspace_if_and_only_if_it_bounds_in_the_original_pair
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
