import C30RSeatSpin.OriginalPhysicalRelativeMayerVietorisGluesActualClassesOnTwoClosedSupports

/-! Mayer–Vietoris for the real affine spaces of relative fillings. Two
prescribed genuine fillers, rather than merely two zero homology classes,
can be matched on the same overlap and glued without losing either
physical germ. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

private theorem originalClosedSupportDoubleZero {n : ℕ} (c : NativeChain X n) : c+c=0 := by
  ext p
  exact (show ∀r : ZMod 2,r+r=0 by decide) _

open Lean in
macro "pinnedActualAffineFillingMV%" last:ident : term => do
  let mod := Name.num `_private.C30RSeatSpin.OriginalPhysicalRelativeMayerVietorisGluesActualClassesOnTwoClosedSupports 0
  let ns := `EMClassification.Tod3.SpinObstruction.C30RSeatSpin
  pure (mkCIdent (mod ++ ns ++ last.getId))

theorem two_genuine_relative_fillers_whose_difference_bounds_on_their_actual_overlap_join_to_one_filler_with_both_of_their_original_germs
    (B D : Set X) (bo : IsOpen B) (do' : IsOpen D) (n : ℕ)
    (z : NativeChain X (n+1)) (hz : originalActualRelativeDegreeCycle (B∩D) n z)
    (b d : NativeChain X (n+2))
    (hb : z+originalStandardDegreeBoundary X (n+1) b∈originalChainIn B (n+1))
    (hd : z+originalStandardDegreeBoundary X (n+1) d∈originalChainIn D (n+1))
    (matchFill : originalActualRelativeDegreeNull (B∪D) (n+1) (b+d)) :
    ∃ f : NativeChain X (n+2),
      (z+originalStandardDegreeBoundary X (n+1) f∈originalChainIn (B∩D) (n+1)) ∧
      originalActualRelativeDegreeNull B (n+1) (f+b) ∧
      originalActualRelativeDegreeNull D (n+1) (f+d) := by
  obtain ⟨v,hv⟩:=matchFill
  change b+d+originalStandardDegreeBoundary X (n+2) v∈originalChainIn (B∪D) (n+2) at hv
  obtain ⟨k,hk⟩:=(pinnedActualAffineFillingMV% originalSupportedUnionSubdividesIntoTwoTrueRelativeOpens)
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
  refine ⟨R+H,?_,?_,?_⟩
  ·
    change z+originalStandardDegreeBoundary X (n+1) (R+H)∈_
    rw [map_add,eH]
    have alg : z+(originalStandardDegreeBoundary X (n+1) R+(z+z'+E))=
        (z'+originalStandardDegreeBoundary X (n+1) R)+E := by
      calc
        _=(z+z)+((z'+originalStandardDegreeBoundary X (n+1) R)+E) := by ac_rfl
        _=_ := by rw [originalClosedSupportDoubleZero,zero_add]
    rw [alg]
    exact (originalChainIn (B∩D) (n+1)).add_mem Rpay EH

  · let Hb := originalNativeIteratedSubdivisionHomotopy X (n+2) k b
    have ex := every_iterated_actual_subdivision_homotopy_has_the_exact_genuine_boundary (n+1) k b
    have supp := original_singular_subdivision_homotopy_keeps_any_actual_subspace k _ hb
    change originalNativeIteratedSubdivisionHomotopy X (n+1) k
      (z+originalStandardDegreeBoundary X (n+1) b)∈_ at supp
    rw [map_add] at supp
    change H+originalNativeIteratedSubdivisionHomotopy X (n+1) k (originalStandardDegreeBoundary X (n+1) b)∈_ at supp
    refine ⟨Hb,?_⟩
    change ((b'+u+H)+b)+originalStandardDegreeBoundary X (n+2) Hb∈_
    rw [show originalStandardDegreeBoundary X (n+2) Hb=
      b+b'+originalNativeIteratedSubdivisionHomotopy X (n+1) k (originalStandardDegreeBoundary X (n+1) b) from ex]
    have sum :
      (b'+u+H+b)+(b+b'+originalNativeIteratedSubdivisionHomotopy X (n+1) k (originalStandardDegreeBoundary X (n+1) b)) =
        u+(H+originalNativeIteratedSubdivisionHomotopy X (n+1) k (originalStandardDegreeBoundary X (n+1) b)) := by
      calc
        _=((b+b)+(b'+b'))+(u+(H+originalNativeIteratedSubdivisionHomotopy X (n+1) k (originalStandardDegreeBoundary X (n+1) b))) := by ac_rfl
        _=_ := by rw [originalClosedSupportDoubleZero,originalClosedSupportDoubleZero,zero_add,zero_add]
    rw [sum]
    exact (originalChainIn B (n+2)).add_mem hu supp
  · let Hd := originalNativeIteratedSubdivisionHomotopy X (n+2) k d
    let E := originalNativeIteratedSubdivisionHomotopy X (n+1) k (originalStandardDegreeBoundary X (n+1) d)
    have ex : originalStandardDegreeBoundary X (n+2) Hd=d+d'+E :=
      every_iterated_actual_subdivision_homotopy_has_the_exact_genuine_boundary (n+1) k d
    have supp := original_singular_subdivision_homotopy_keeps_any_actual_subspace k _ hd
    change originalNativeIteratedSubdivisionHomotopy X (n+1) k
      (z+originalStandardDegreeBoundary X (n+1) d)∈_ at supp
    rw [map_add] at supp
    change H+E∈_ at supp
    refine ⟨Hd+v',?_⟩
    change (R+H+d)+originalStandardDegreeBoundary X (n+2) (Hd+v')∈_
    rw [other,map_add,ex]
    let P := originalStandardDegreeBoundary X (n+2) v'
    have sum : (d'+w+P+H+d)+(d+d'+E+P)=w+(H+E) := by
      calc
        _=((d+d)+(d'+d')+(P+P))+(w+(H+E)) := by ac_rfl
        _=_ := by simp only [originalClosedSupportDoubleZero,zero_add]
    change (d'+w+P+H+d)+(d+d'+E+P)∈_
    rw [sum]
    exact (originalChainIn D (n+2)).add_mem hw supp

#print axioms two_genuine_relative_fillers_whose_difference_bounds_on_their_actual_overlap_join_to_one_filler_with_both_of_their_original_germs
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
