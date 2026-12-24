import C30RSeatSpin.OriginalPhysicalRelativeMayerVietorisGluesActualClassesOnTwoClosedSupports

/-! The injective end of the genuine relative Mayer–Vietoris comparison.
The only obstruction to identifying compatible fills on the union of
two real closed supports is an actual next-degree class on their
intersection. It is charged on the same original singular carrier. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

def OriginalActualRelativeDegreeAllBound (B : Set X) (n : ℕ) : Prop :=
  ∀ z : NativeChain X (n+1),
     originalActualRelativeDegreeCycle B n z → originalActualRelativeDegreeNull B n z

private theorem originalClosedSupportDoubleZero {n : ℕ} (c : NativeChain X n) : c+c=0 := by
  ext p
  exact (show ∀r : ZMod 2,r+r=0 by decide) _

open Lean in
macro "pinnedOriginalClosedMVProof%" last:ident : term => do
  let mod := Name.num `_private.C30RSeatSpin.OriginalPhysicalRelativeMayerVietorisGluesActualClassesOnTwoClosedSupports 0
  let ns := `EMClassification.Tod3.SpinObstruction.C30RSeatSpin
  pure (mkCIdent (mod ++ ns ++ last.getId))

theorem a_true_relative_cycle_bounding_on_each_of_two_original_closed_supports_bounds_on_their_union_if_the_actual_higher_intersection_class_vanishes
    (B D : Set X) (bo : IsOpen B) (do' : IsOpen D) (n : ℕ)
    (higher : OriginalActualRelativeDegreeAllBound (B∪D) (n+1))
    (z : NativeChain X (n+1)) (hz : originalActualRelativeDegreeCycle (B∩D) n z)
    (bNull : originalActualRelativeDegreeNull B n z) (dNull : originalActualRelativeDegreeNull D n z) :
    originalActualRelativeDegreeNull (B∩D) n z := by
  obtain ⟨b,hb⟩:=bNull
  obtain ⟨d,hd⟩:=dNull
  change z+originalStandardDegreeBoundary X (n+1) b∈originalChainIn B (n+1) at hb
  change z+originalStandardDegreeBoundary X (n+1) d∈originalChainIn D (n+1) at hd
  let A := b+d
  have Aclosed : originalActualRelativeDegreeCycle (B∪D) (n+1) A := by
    have T := (originalChainIn (B∪D) (n+1)).add_mem
      (original_chain_inside_mono Set.subset_union_left hb) (original_chain_inside_mono Set.subset_union_right hd)
    change originalStandardDegreeBoundary X (n+1) (b+d)∈_
    rw [map_add]
    have alg : (z+originalStandardDegreeBoundary X (n+1) b)+(z+originalStandardDegreeBoundary X (n+1) d)=
        originalStandardDegreeBoundary X (n+1) b+originalStandardDegreeBoundary X (n+1) d := by
      calc
        _=(z+z)+(originalStandardDegreeBoundary X (n+1) b+originalStandardDegreeBoundary X (n+1) d) := by ac_rfl
        _=_ := by rw [originalClosedSupportDoubleZero,zero_add]
    rw [alg] at T
    exact T
  obtain ⟨v,hv⟩:=higher A Aclosed
  change b+d+originalStandardDegreeBoundary X (n+2) v∈originalChainIn (B∪D) (n+2) at hv
  obtain ⟨k,hk⟩:=(pinnedOriginalClosedMVProof% originalSupportedUnionSubdividesIntoTwoTrueRelativeOpens)
    B D bo do' (n+2) _ hv
  obtain ⟨u,hu,w,hw,eq⟩:=hk k le_rfl
  let b' := originalGenuineSubdivisionIterate X (n+2) k b
  let d' := originalGenuineSubdivisionIterate X (n+2) k d
  let v' := originalGenuineSubdivisionIterate X (n+3) k v
  let z' := originalGenuineSubdivisionIterate X (n+1) k z
  let R := b'+u
  rw [map_add,map_add,←every_iterated_actual_subdivision_preserves_the_same_genuine_boundary] at eq
  change u+w=b'+d'+originalStandardDegreeBoundary X (n+2) v' at eq
  have other : R=d'+w+originalStandardDegreeBoundary X (n+2) v' := by
    change b'+u=_
    calc
      _=(b'+u)+(w+w) := by rw [originalClosedSupportDoubleZero,add_zero]
      _=(b'+w)+(u+w) := by ac_rfl
      _=(b'+b')+(d'+w+originalStandardDegreeBoundary X (n+2) v') := by rw [eq]; ac_rfl
      _=_ := by rw [originalClosedSupportDoubleZero,zero_add]
  have b'cost : z'+originalStandardDegreeBoundary X (n+1) b'∈originalChainIn B (n+1) := by
    have out := original_singular_subdivision_keeps_any_actual_subspace k _ hb
    rw [map_add,←every_iterated_actual_subdivision_preserves_the_same_genuine_boundary] at out
    exact out
  have d'cost : z'+originalStandardDegreeBoundary X (n+1) d'∈originalChainIn D (n+1) := by
    have out := original_singular_subdivision_keeps_any_actual_subspace k _ hd
    rw [map_add,←every_iterated_actual_subdivision_preserves_the_same_genuine_boundary] at out
    exact out
  have Rpay : z'+originalStandardDegreeBoundary X (n+1) R∈originalChainIn (B∩D) (n+1) := by
    apply original_chain_inside_both
    · have h := original_genuine_boundary_stays_in_its_original_subspace B (n+1) u hu
      change z'+originalStandardDegreeBoundary X (n+1) (b'+u)∈_
      rw [map_add,←add_assoc z']
      exact (originalChainIn B (n+1)).add_mem b'cost h
    · have h := original_genuine_boundary_stays_in_its_original_subspace D (n+1) w hw
      rw [other,map_add,map_add,original_standard_degree_two_successive_boundaries_are_zero,add_zero,←add_assoc z']
      exact (originalChainIn D (n+1)).add_mem d'cost h
  let H := originalNativeIteratedSubdivisionHomotopy X (n+1) k z
  let E := originalNativeIteratedSubdivisionHomotopy X n k (originalStandardDegreeBoundary X n z)
  have EH : E∈originalChainIn (B∩D) (n+1) := original_singular_subdivision_homotopy_keeps_any_actual_subspace k _ hz
  have eH : originalStandardDegreeBoundary X (n+1) H=z+z'+E :=
    every_iterated_actual_subdivision_homotopy_has_the_exact_genuine_boundary n k z
  refine ⟨R+H,?_⟩
  change z+originalStandardDegreeBoundary X (n+1) (R+H)∈_
  rw [map_add,eH]
  have alg : z+(originalStandardDegreeBoundary X (n+1) R+(z+z'+E))=
      (z'+originalStandardDegreeBoundary X (n+1) R)+E := by
    calc
      _=(z+z)+((z'+originalStandardDegreeBoundary X (n+1) R)+E) := by ac_rfl
      _=_ := by rw [originalClosedSupportDoubleZero,zero_add]
  rw [alg]
  exact (originalChainIn (B∩D) (n+1)).add_mem Rpay EH

theorem higher_vanishing_of_two_actual_closed_supports_and_their_true_intersection_pays_higher_vanishing_on_their_union
    (B D : Set X) (bo : IsOpen B) (do' : IsOpen D) (n : ℕ)
    (b : OriginalActualRelativeDegreeAllBound B n) (d : OriginalActualRelativeDegreeAllBound D n)
    (i : OriginalActualRelativeDegreeAllBound (B∪D) (n+1)) :
    OriginalActualRelativeDegreeAllBound (B∩D) n := by
  intro z hz
  have db : originalActualRelativeDegreeCycle B n z := original_chain_inside_mono Set.inter_subset_left hz
  have dd : originalActualRelativeDegreeCycle D n z := original_chain_inside_mono Set.inter_subset_right hz
  exact a_true_relative_cycle_bounding_on_each_of_two_original_closed_supports_bounds_on_their_union_if_the_actual_higher_intersection_class_vanishes
    B D bo do' n i z hz (b z db) (d z dd)

#print axioms a_true_relative_cycle_bounding_on_each_of_two_original_closed_supports_bounds_on_their_union_if_the_actual_higher_intersection_class_vanishes
#print axioms higher_vanishing_of_two_actual_closed_supports_and_their_true_intersection_pays_higher_vanishing_on_their_union
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
