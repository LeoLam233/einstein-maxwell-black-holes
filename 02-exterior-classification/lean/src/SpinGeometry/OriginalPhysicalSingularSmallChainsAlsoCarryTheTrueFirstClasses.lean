import C30RSeatSpin.OriginalPhysicalSingularSmallChainsCarryExactlyTheOriginalSecondHomology

/-! The degree-one half of the same genuine subdivided-chain
comparison. In degree zero the actual geometric parameter homotopy
is zero, so every first-degree chain receives the exact
identity-plus-subdivision equation without any endpoint correction.
Used for the local sphere orientation calculation. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

private theorem sameOneChainTwice {n : ℕ} (x : NativeChain X n) : x+x=0 := by
  ext s
  change x s+x s=0
  exact (show ∀c : ZMod 2,c+c=0 by decide) _

theorem the_actual_parameter_subdivision_homotopy_in_degree_one_has_its_same_genuine_boundary
    (z : NativeChain X 1) :
    nativeDel2 X (originalNativeSingularSubdivisionHomotopy X 1 z)=
      z+originalPhysicalSingularSubdivision X 1 z := by
  have t : (nativeDel2 X).comp (originalNativeSingularSubdivisionHomotopy X 1)=
      LinearMap.id+originalPhysicalSingularSubdivision X 1 := by
    apply Finsupp.lhom_ext
    intro s r
    have repr : Finsupp.single s r=r • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
    rw [repr,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply,
      originalNativeSingularSubdivisionHomotopy_generator,
      original_native_singular_triangle_affine_chain_boundary_is_the_identical_two_boundary,
      originalPhysicalSingularSubdivision_generator]
    have H := the_true_original_barycentric_subdivision_parameter_homotopy_has_its_actual_boundary (0:ℕ)
    change originalAffineBoundary (NativeSimplex 1) 1 (originalNativeStandardSubdivisionHomotopy 1)=_ at H
    rw [H]
    simp only [originalNativeStandardSubdivisionHomotopy,map_add,map_zero,Finset.sum_const_zero,add_zero,
      originalAffineChainOnIdentity_keeps_the_unchanged_singular_map]
  exact LinearMap.congr_fun t z

theorem the_actual_iterated_subdivision_homotopy_in_degree_one_has_its_same_genuine_boundary
    (k : ℕ) (z : NativeChain X 1) :
    nativeDel2 X (originalNativeIteratedSubdivisionHomotopy X 1 k z)=
      z+originalGenuineSubdivisionIterate X 1 k z := by
  induction k with
  | zero =>
    change nativeDel2 X 0=z+z
    rw [map_zero,sameOneChainTwice]
  | succ k h =>
    let S := originalGenuineSubdivisionIterate X 1 k z
    change nativeDel2 X ((originalNativeSingularSubdivisionHomotopy X 1) S+
      originalNativeIteratedSubdivisionHomotopy X 1 k z)=
        z+originalPhysicalSingularSubdivision X 1 S
    rw [map_add,the_actual_parameter_subdivision_homotopy_in_degree_one_has_its_same_genuine_boundary,h]
    calc
      _=(S+S)+(z+originalPhysicalSingularSubdivision X 1 S) := by dsimp only [S]; ac_rfl
      _=_ := by rw [sameOneChainTwice,zero_add]

variable {I : Type*}

theorem every_actual_original_one_cycle_has_a_genuine_small_representative_with_its_same_full_two_filling
    (U : I→Set X) (opened : ∀i,IsOpen (U i)) (cover : ∀x,∃i,x∈U i)
    (z : NativeChain X 1) (closed : nativeDel1 X z=0) :
    ∃ s∈originalSmallSingularChains U 1,nativeDel1 X s=0 ∧
      ∃ w : NativeChain X 2,z=s+nativeDel2 X w := by
  obtain ⟨k,hk⟩:=every_finite_original_mod_two_singular_chain_in_degree_at_most_three_subdivides_small_on_the_actual_open_cover
    U opened cover (by decide : 1≤3) z
  let s := originalGenuineSubdivisionIterate X 1 k z
  let w := originalNativeIteratedSubdivisionHomotopy X 1 k z
  have wbd : nativeDel2 X w=z+s :=
    the_actual_iterated_subdivision_homotopy_in_degree_one_has_its_same_genuine_boundary k z
  have sb : nativeDel1 X s=0 := by
    have B := congrArg (nativeDel1 X) wbd
    rw [nativeDel1_del2,map_add,closed,zero_add] at B
    exact B.symm
  refine ⟨s,hk k le_rfl,sb,w,?_⟩
  rw [wbd]
  calc
    z=z+(s+s) := by rw [sameOneChainTwice,add_zero]
    _=s+(z+s) := by ac_rfl

theorem an_original_small_one_chain_that_bounds_has_a_genuine_small_original_two_filling
    (U : I→Set X) (opened : ∀i,IsOpen (U i)) (cover : ∀x,∃i,x∈U i)
    (z : NativeChain X 1) (small : z∈originalSmallSingularChains U 1)
    (w : NativeChain X 2) (bound : nativeDel2 X w=z) :
    ∃ r∈originalSmallSingularChains U 2,nativeDel2 X r=z := by
  obtain ⟨k,hk⟩:=every_finite_original_mod_two_singular_chain_in_degree_at_most_three_subdivides_small_on_the_actual_open_cover
    U opened cover (by decide : 2≤3) w
  let r := originalGenuineSubdivisionIterate X 2 k w+originalNativeIteratedSubdivisionHomotopy X 1 k z
  have hs : r∈originalSmallSingularChains U 2 :=
    (originalSmallSingularChains U 2).add_mem (hk k le_rfl)
      (all_original_iterated_parameter_homotopies_preserve_the_true_small_chain_submodule U 1 k z small)
  refine ⟨r,hs,?_⟩
  dsimp only [r]
  rw [map_add,the_iterate_of_the_same_original_singular_subdivision_commutes_with_the_actual_two_boundary,bound,
    the_actual_iterated_subdivision_homotopy_in_degree_one_has_its_same_genuine_boundary]
  let s := originalGenuineSubdivisionIterate X 1 k z
  calc
    _=z+(s+s) := by dsimp only [s]; ac_rfl
    _=_ := by rw [sameOneChainTwice,add_zero]

#print axioms every_actual_original_one_cycle_has_a_genuine_small_representative_with_its_same_full_two_filling
#print axioms an_original_small_one_chain_that_bounds_has_a_genuine_small_original_two_filling
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
