import C30RSeatSpin.OriginalPhysicalSmallSingularChainsSplitIntoTheirTrueSubspaces

/-! Relative excision at exactly the original dimension needed for the
compact-core obstruction. If a closed physical region lies in the
interior of the relative set, its complement has the same genuine
relative two-dimensional singular classes. The witnesses are actual
original simplices and their actual boundaries. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped BigOperators Topology
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

private theorem original_mod_two_chain_add_self {n : ℕ} (z : NativeChain X n) : z+z=0 := by
  ext s
  change z s+z s=0
  have h : ∀c : ZMod 2,c+c=0 := by decide
  exact h _

private theorem original_mod_two_chain_add_left_cancel {n : ℕ} (z y : NativeChain X n) :
    z+(z+y)=y := by rw [←add_assoc,original_mod_two_chain_add_self,zero_add]

def originalRelativeTwoCycle (B : Set X) (z : NativeChain X 2) : Prop :=
  nativeDel2 X z∈originalChainIn B 1

def originalRelativeTwoNull (B : Set X) (z : NativeChain X 2) : Prop :=
  ∃ w : NativeChain X 3,z+nativeDel3 X w∈originalChainIn B 2

private theorem actual_binary_cover_can_excise_the_closed_original_subspace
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

theorem the_same_original_relative_two_class_has_a_genuine_representative_away_from_every_excisable_closed_subspace
    (B Z : Set X) (closed : IsClosed Z) (within : Z⊆interior B)
    (z : NativeChain X 2) (hz : originalRelativeTwoCycle B z) :
    ∃ s : NativeChain (Zᶜ : Set X) 2, originalRelativeTwoCycle (Subtype.val ⁻¹' B) s ∧
      ∃ h : NativeChain X 3,
        z+nativeSubspacePush (Zᶜ : Set X) 2 s+nativeDel3 X h∈originalChainIn B 2 := by
  let U := Zᶜ
  let V := interior B
  obtain ⟨opened,cover⟩:=actual_binary_cover_can_excise_the_closed_original_subspace B Z closed within
  obtain ⟨k,hk⟩:=every_finite_original_mod_two_singular_chain_in_degree_at_most_three_subdivides_small_on_the_actual_open_cover
    (originalTwoPhysicalRooms U V) opened cover (by decide : 2≤3) z
  let z' := originalGenuineSubdivisionIterate X 2 k z
  obtain ⟨u,hu,v,hv,h⟩:=original_small_singular_chain_in_two_rooms_splits_as_two_actual_subspace_chains
    U V z' (hk k le_rfl)
  obtain ⟨s,rfl⟩:=hu
  change nativeDel2 X z∈originalChainIn B 1 at hz
  have dz' : nativeDel2 X z'∈originalChainIn B 1 := by
    dsimp only [z']
    rw [the_iterate_of_the_same_original_singular_subdivision_commutes_with_the_actual_two_boundary]
    exact original_singular_subdivision_keeps_any_actual_subspace k _ hz
  have vb : v∈originalChainIn B 2 := original_chain_inside_mono interior_subset hv
  have vbd := original_two_boundary_keeps_any_actual_subspace vb
  have sd : nativeDel2 X (nativeSubspacePush U 2 s)=nativeDel2 X z'+nativeDel2 X v := by
    rw [←h,map_add,add_assoc,original_mod_two_chain_add_self,add_zero]
  have ds : originalRelativeTwoCycle (Subtype.val ⁻¹' B) s := by
    apply original_subspace_membership_descends_into_the_same_true_open_subspace U B
    change nativeSubspacePush U 1 (nativeDel2 U s)∈originalChainIn B 1
    change nativeChainPush (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X)) 1 (nativeDel2 U s)∈_
    rw [←nativeDel2_push (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X)) s]
    change nativeDel2 X (nativeSubspacePush U 2 s)∈_
    rw [sd]
    exact (originalChainIn B 1).add_mem dz' vbd
  let w := originalNativeIteratedSubdivisionHomotopy X 2 k z
  let b := originalNativeIteratedSubdivisionHomotopy X 1 k (nativeDel2 X z)
  have hb : b∈originalChainIn B 2 := original_singular_subdivision_homotopy_keeps_any_actual_subspace k _ hz
  have wbd : nativeDel3 X w=z+z'+b :=
    the_actual_original_iterated_subdivision_homotopy_has_the_same_degree_two_chain_equation k z
  refine ⟨s,ds,w,?_⟩
  change z+nativeSubspacePush U 2 s+nativeDel3 X w∈originalChainIn B 2
  rw [wbd,←h]
  have compat : z+nativeSubspacePush U 2 s+(z+(nativeSubspacePush U 2 s+v)+b)=v+b := by
    calc
      _=(z+z)+(nativeSubspacePush U 2 s+nativeSubspacePush U 2 s)+(v+b) := by ac_rfl
      _=_ := by rw [original_mod_two_chain_add_self,original_mod_two_chain_add_self,zero_add,zero_add]
  rw [compat]
  exact (originalChainIn B 2).add_mem vb hb

theorem a_relative_two_cycle_in_the_actual_excision_region_bounds_there_if_and_only_if_it_bounds_in_the_original_pair
    (B Z : Set X) (closed : IsClosed Z) (within : Z⊆interior B)
    (s : NativeChain (Zᶜ : Set X) 2) (hs : originalRelativeTwoCycle (Subtype.val ⁻¹' B) s) :
    originalRelativeTwoNull (Subtype.val ⁻¹' B) s ↔ originalRelativeTwoNull B (nativeSubspacePush (Zᶜ : Set X) 2 s) := by
  let U := Zᶜ
  let V := interior B
  let z := nativeSubspacePush U 2 s
  let i : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨nativeSubspacePush U 3 w,?_⟩
    have h := original_subspace_membership_ascends_into_the_same_ambient_space U B _ hw
    change nativeChainPush i 2 (s+nativeDel3 U w)∈originalChainIn B 2 at h
    rw [map_add,←nativeDel3_push i w] at h
    exact h
  · rintro ⟨w,hw⟩
    change z+nativeDel3 X w∈originalChainIn B 2 at hw
    have hz : nativeDel2 X z∈originalChainIn B 1 := by
      change nativeDel2 X (nativeChainPush i 2 s)∈originalChainIn B 1
      rw [nativeDel2_push]
      exact original_subspace_membership_ascends_into_the_same_ambient_space U B _ hs
    obtain ⟨opened,cover⟩:=actual_binary_cover_can_excise_the_closed_original_subspace B Z closed within
    obtain ⟨k,hk⟩:=every_finite_original_mod_two_singular_chain_in_degree_at_most_three_subdivides_small_on_the_actual_open_cover
      (originalTwoPhysicalRooms U V) opened cover (by decide : 3≤3) w
    let w' := originalGenuineSubdivisionIterate X 3 k w
    let z' := originalGenuineSubdivisionIterate X 2 k z
    obtain ⟨u,hu,v,hv,h⟩:=original_small_singular_chain_in_two_rooms_splits_as_two_actual_subspace_chains
      U V w' (hk k le_rfl)
    let H := originalNativeIteratedSubdivisionHomotopy X 2 k z
    let b := originalNativeIteratedSubdivisionHomotopy X 1 k (nativeDel2 X z)
    have hb : b∈originalChainIn B 2 := original_singular_subdivision_homotopy_keeps_any_actual_subspace k _ hz
    have HU : H∈originalChainIn U 3 :=
      original_singular_subdivision_homotopy_keeps_any_actual_subspace k _ ⟨s,rfl⟩
    have wbd : nativeDel3 X H=z+z'+b :=
      the_actual_original_iterated_subdivision_homotopy_has_the_same_degree_two_chain_equation k z
    have vb : nativeDel3 X v∈originalChainIn B 2 :=
      original_three_boundary_keeps_any_actual_subspace (original_chain_inside_mono interior_subset hv)
    have surplus : z'+nativeDel3 X w'∈originalChainIn B 2 := by
      have h' := original_singular_subdivision_keeps_any_actual_subspace k _ hw
      rw [map_add,←the_iterate_of_the_same_original_singular_subdivision_commutes_with_the_actual_three_boundary] at h'
      exact h'
    have clip : z'+nativeDel3 X u∈originalChainIn B 2 := by
      have e : z'+nativeDel3 X u=(z'+nativeDel3 X w')+nativeDel3 X v := by
        rw [←h,map_add]
        symm
        calc
          _=(z'+nativeDel3 X u)+(nativeDel3 X v+nativeDel3 X v) := by ac_rfl
          _=_ := by rw [original_mod_two_chain_add_self,add_zero]
      rw [e]
      exact (originalChainIn B 2).add_mem surplus vb
    have lift : u+H∈originalChainIn U 3 := (originalChainIn U 3).add_mem hu HU
    obtain ⟨c,hc⟩:=lift
    refine ⟨c,original_subspace_membership_descends_into_the_same_true_open_subspace U B _ ?_⟩
    change nativeChainPush i 2 (s+nativeDel3 U c)∈originalChainIn B 2
    rw [map_add,←nativeDel3_push i c]
    change z+nativeDel3 X (nativeSubspacePush U 3 c)∈_
    rw [hc,map_add,wbd]
    have e : z+(nativeDel3 X u+(z+z'+b))=(z'+nativeDel3 X u)+b := by
      calc
        _=(z+z)+((z'+nativeDel3 X u)+b) := by ac_rfl
        _=_ := by rw [original_mod_two_chain_add_self,zero_add]
    rw [e]
    exact (originalChainIn B 2).add_mem clip hb

theorem original_relative_two_exactness_iff_all_its_actual_relative_two_cycles_bound
    (B : Set X) :
    (nativeRelativeDel2 B).ker≤(nativeRelativeDel3 B).range ↔
      ∀z : NativeChain X 2,originalRelativeTwoCycle B z → originalRelativeTwoNull B z := by
  let S (n : ℕ) := originalChainIn B n
  have T (z : NativeChain X 2) : (S 2).mkQ z∈(nativeRelativeDel2 B).ker ↔ originalRelativeTwoCycle B z := by
    change (nativeRelativeDel2 B) ((S 2).mkQ z)=0 ↔ _
    change nativeDel2 X z∈(S 1).mkQ.ker ↔ nativeDel2 X z∈S 1
    rw [Submodule.ker_mkQ]
  have Q (z : NativeChain X 2) : (S 2).mkQ z∈(nativeRelativeDel3 B).range ↔ originalRelativeTwoNull B z := by
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨w,rfl⟩:=(S 3).mkQ_surjective a
      change (S 2).mkQ (nativeDel3 X w)=(S 2).mkQ z at ha
      have hg : z+nativeDel3 X w∈(S 2).mkQ.ker := by
        change (S 2).mkQ (z+nativeDel3 X w)=0
        rw [map_add,ha,←map_add,original_mod_two_chain_add_self z,map_zero]
      exact ⟨w,by simpa only [Submodule.ker_mkQ] using hg⟩
    · rintro ⟨w,hw⟩
      refine ⟨(S 3).mkQ w,?_⟩
      change (S 2).mkQ (nativeDel3 X w)=(S 2).mkQ z
      have hg : (S 2).mkQ (z+nativeDel3 X w)=0 := by
        change z+nativeDel3 X w∈(S 2).mkQ.ker
        rw [Submodule.ker_mkQ]
        exact hw
      rw [map_add] at hg
      have r : ∀b : NativeRelativeChain B 2,b+b=0 := by
        intro b
        obtain ⟨v,rfl⟩:=(S 2).mkQ_surjective b
        rw [←map_add,original_mod_two_chain_add_self,map_zero]
      exact add_left_cancel (hg.trans (r ((S 2).mkQ z)).symm)
  constructor
  · intro h z hz
    exact (Q z).1 (h ((T z).2 hz))
  · intro h x hx
    obtain ⟨z,rfl⟩:=(S 2).mkQ_surjective x
    exact (Q z).2 (h z ((T z).1 hx))

theorem excising_a_closed_subspace_inside_the_true_relative_region_preserves_actual_mod_two_singular_second_exactness
    (B Z : Set X) (closed : IsClosed Z) (within : Z⊆interior B) :
    (nativeRelativeDel2 B).ker≤(nativeRelativeDel3 B).range ↔
      (nativeRelativeDel2 (Subtype.val ⁻¹' B : Set (Zᶜ : Set X))).ker≤
        (nativeRelativeDel3 (Subtype.val ⁻¹' B : Set (Zᶜ : Set X))).range := by
  let U := Zᶜ
  let f : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩
  rw [original_relative_two_exactness_iff_all_its_actual_relative_two_cycles_bound,
    original_relative_two_exactness_iff_all_its_actual_relative_two_cycles_bound]
  constructor
  · intro h s hs
    apply (a_relative_two_cycle_in_the_actual_excision_region_bounds_there_if_and_only_if_it_bounds_in_the_original_pair
      B Z closed within s hs).2
    apply h
    change nativeDel2 X (nativeChainPush f 2 s)∈originalChainIn B 1
    rw [nativeDel2_push]
    exact original_subspace_membership_ascends_into_the_same_ambient_space U B _ hs
  · intro h z hz
    obtain ⟨s,hs,w,hw⟩:=the_same_original_relative_two_class_has_a_genuine_representative_away_from_every_excisable_closed_subspace
      B Z closed within z hz
    obtain ⟨u,hu⟩:=(a_relative_two_cycle_in_the_actual_excision_region_bounds_there_if_and_only_if_it_bounds_in_the_original_pair
      B Z closed within s hs).1 (h s hs)
    refine ⟨w+u,?_⟩
    rw [map_add]
    have e : z+(nativeDel3 X w+nativeDel3 X u)=
        (z+nativeSubspacePush U 2 s+nativeDel3 X w)+(nativeSubspacePush U 2 s+nativeDel3 X u) := by
      calc
        _=(z+(nativeDel3 X w+nativeDel3 X u))+(nativeSubspacePush U 2 s+nativeSubspacePush U 2 s) := by
          rw [original_mod_two_chain_add_self,add_zero]
        _=_ := by ac_rfl
    rw [e]
    exact (originalChainIn B 2).add_mem hw hu

#print axioms the_same_original_relative_two_class_has_a_genuine_representative_away_from_every_excisable_closed_subspace
#print axioms a_relative_two_cycle_in_the_actual_excision_region_bounds_there_if_and_only_if_it_bounds_in_the_original_pair
#print axioms excising_a_closed_subspace_inside_the_true_relative_region_preserves_actual_mod_two_singular_second_exactness
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
