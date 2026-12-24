import C30RSeatSpin.OriginalPhysicalClosedExcisionPreservesEveryActualPositiveDegreeRelativeClass

/-! The relative Mayer–Vietoris comparison of two actual closed physical
supports, represented by the complements B and D. The equations are on
the same true singular chains. All support gluing is paid by their
finite real subdivision into the two relative opens. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem originalRealSupportsSumTwice {n : ℕ} (c : NativeChain X n) : c+c=0 := by
  ext p
  exact (show ∀r : ZMod 2,r+r=0 by decide) _

private theorem the_same_affine_subchain_construction_commutes_with_the_true_singular_push
    (f : C(X,Y)) {d n : ℕ} (s : C(NativeSimplex d,X)) (z : OriginalAffineChain (NativeSimplex d) n) :
    nativeChainPush f n (affineChainOnTheSameOriginalSingularMap s z)=
      affineChainOnTheSameOriginalSingularMap (f.comp s) z := by
  have H : (nativeChainPush f n).comp (affineChainOnTheSameOriginalSingularMap s)=
      affineChainOnTheSameOriginalSingularMap (f.comp s) := by
    apply Finsupp.lhom_ext
    intro v r
    have repr : Finsupp.single v r=r • originalAffineGenerator v := by simp [originalAffineGenerator,Finsupp.smul_single]
    rw [repr,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,affineChainOnTheSameOriginalSingularMap_generator,
      nativeChainPush_on_generator,ContinuousMap.comp_assoc]
  exact LinearMap.congr_fun H z

theorem the_same_actual_iterated_subdivision_commutes_with_every_true_singular_push
    (f : C(X,Y)) (n k : ℕ) (z : NativeChain X n) :
    nativeChainPush f n (originalGenuineSubdivisionIterate X n k z)=
      originalGenuineSubdivisionIterate Y n k (nativeChainPush f n z) := by
  have E : (nativeChainPush f n).comp (originalPhysicalSingularSubdivision X n)=
    (originalPhysicalSingularSubdivision Y n).comp (nativeChainPush f n) := by
    apply Finsupp.lhom_ext
    intro s r
    have repr : Finsupp.single s r=r • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
    rw [repr,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,originalPhysicalSingularSubdivision_generator,
      nativeChainPush_on_generator,the_same_affine_subchain_construction_commutes_with_the_true_singular_push]
  induction k with
  | zero => rfl
  | succ k h =>
    change nativeChainPush f n (originalPhysicalSingularSubdivision X n (originalGenuineSubdivisionIterate X n k z))=
      originalPhysicalSingularSubdivision Y n (originalGenuineSubdivisionIterate Y n k (nativeChainPush f n z))
    rw [←h]
    exact LinearMap.congr_fun E _

private theorem originalSupportedUnionSubdividesIntoTwoTrueRelativeOpens
    (B D : Set X) (bo : IsOpen B) (do' : IsOpen D)
    (n : ℕ) (z : NativeChain X n) (hz : z∈originalChainIn (B∪D) n) :
    ∃ k : ℕ,∀ m≥k, ∃ a∈originalChainIn B n, ∃ b∈originalChainIn D n,
      a+b=originalGenuineSubdivisionIterate X n m z := by
  let W := B∪D
  let b₀ : Set W := Subtype.val ⁻¹' B
  let d₀ : Set W := Subtype.val ⁻¹' D
  let i : C(W,X) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨w,rfl⟩:=hz
  let F := originalTwoPhysicalRooms b₀ d₀
  have Fo : ∀ k,IsOpen (F k) := by
    intro j
    cases j
    · exact bo.preimage continuous_subtype_val
    · exact do'.preimage continuous_subtype_val
  have Fc (x : W) : ∃k,x∈F k := by
    rcases x.property with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨k,hk⟩:=every_finite_original_mod_two_singular_chain_of_any_degree_subdivides_small_on_the_actual_open_cover F Fo Fc w
  refine ⟨k,fun m hm=>?_⟩
  obtain ⟨a,ha,b,hb,ab⟩:=original_small_singular_chain_in_two_rooms_splits_as_two_actual_subspace_chains
    b₀ d₀ _ (hk m hm)
  refine ⟨nativeChainPush i n a,original_subspace_membership_ascends_into_the_same_ambient_space W B _ ha,
    nativeChainPush i n b,original_subspace_membership_ascends_into_the_same_ambient_space W D _ hb,?_⟩
  change nativeChainPush i n a+nativeChainPush i n b=
    originalGenuineSubdivisionIterate X n m (nativeChainPush i n w)
  rw [←map_add,ab,the_same_actual_iterated_subdivision_commutes_with_every_true_singular_push]

theorem compatible_actual_relative_classes_on_two_true_complements_glue_to_one_class_on_the_same_union_of_closed_supports
    (B D : Set X) (bo : IsOpen B) (do' : IsOpen D) (n : ℕ)
    (zB zD : NativeChain X (n+1))
    (hB : originalActualRelativeDegreeCycle B n zB) (hD : originalActualRelativeDegreeCycle D n zD)
    (same : originalActualRelativeDegreeNull (B∪D) n (zB+zD)) :
    ∃ z : NativeChain X (n+1),originalActualRelativeDegreeCycle (B∩D) n z ∧
      originalActualRelativeDegreeNull B n (z+zB) ∧ originalActualRelativeDegreeNull D n (z+zD) := by
  obtain ⟨w,hw⟩:=same
  change zB+zD+originalStandardDegreeBoundary X (n+1) w∈originalChainIn (B∪D) (n+1) at hw
  obtain ⟨k,hk⟩:=originalSupportedUnionSubdividesIntoTwoTrueRelativeOpens B D bo do' (n+1) _ hw
  obtain ⟨b,hb,d,hd,read⟩:=hk k le_rfl
  let SB := originalGenuineSubdivisionIterate X (n+1) k zB
  let SD := originalGenuineSubdivisionIterate X (n+1) k zD
  let W := originalGenuineSubdivisionIterate X (n+2) k w
  let z := SB+b
  rw [map_add,map_add,←every_iterated_actual_subdivision_preserves_the_same_genuine_boundary] at read
  change b+d=SB+SD+originalStandardDegreeBoundary X (n+1) W at read
  have other : z=SD+d+originalStandardDegreeBoundary X (n+1) W := by
    change SB+b=_
    calc
      _=(SB+b)+(d+d) := by rw [originalRealSupportsSumTwice,add_zero]
      _=(SB+d)+(b+d) := by ac_rfl
      _=(SB+SB)+(SD+d+originalStandardDegreeBoundary X (n+1) W) := by rw [read]; ac_rfl
      _=_ := by rw [originalRealSupportsSumTwice,zero_add]
  have bs : originalStandardDegreeBoundary X n SB∈originalChainIn B n := by
    dsimp only [SB]
    rw [every_iterated_actual_subdivision_preserves_the_same_genuine_boundary]
    exact original_singular_subdivision_keeps_any_actual_subspace k _ hB
  have ds : originalStandardDegreeBoundary X n SD∈originalChainIn D n := by
    dsimp only [SD]
    rw [every_iterated_actual_subdivision_preserves_the_same_genuine_boundary]
    exact original_singular_subdivision_keeps_any_actual_subspace k _ hD
  refine ⟨z,?_,?_,?_⟩
  · change originalStandardDegreeBoundary X n z∈originalChainIn (B∩D) n
    apply original_chain_inside_both
    · change originalStandardDegreeBoundary X n (SB+b)∈_
      rw [map_add]
      exact (originalChainIn B n).add_mem bs (original_genuine_boundary_stays_in_its_original_subspace B n b hb)
    · rw [other,map_add,map_add,original_standard_degree_two_successive_boundaries_are_zero,add_zero]
      exact (originalChainIn D n).add_mem ds (original_genuine_boundary_stays_in_its_original_subspace D n d hd)
  · let H := originalNativeIteratedSubdivisionHomotopy X (n+1) k zB
    let E := originalNativeIteratedSubdivisionHomotopy X n k (originalStandardDegreeBoundary X n zB)
    have EH : E∈originalChainIn B (n+1) := original_singular_subdivision_homotopy_keeps_any_actual_subspace k _ hB
    refine ⟨H,?_⟩
    change z+zB+originalStandardDegreeBoundary X (n+1) H∈_
    have eq : originalStandardDegreeBoundary X (n+1) H=zB+SB+E :=
      every_iterated_actual_subdivision_homotopy_has_the_exact_genuine_boundary n k zB
    rw [eq]
    change (SB+b)+zB+(zB+SB+E)∈_
    have algebra : (SB+b)+zB+(zB+SB+E)=b+E := by
      calc
        _=(SB+SB)+(zB+zB)+(b+E) := by ac_rfl
        _=_ := by rw [originalRealSupportsSumTwice,originalRealSupportsSumTwice,zero_add,zero_add]
    rw [algebra]
    exact (originalChainIn B (n+1)).add_mem hb EH
  · let H := originalNativeIteratedSubdivisionHomotopy X (n+1) k zD
    let E := originalNativeIteratedSubdivisionHomotopy X n k (originalStandardDegreeBoundary X n zD)
    have EH : E∈originalChainIn D (n+1) := original_singular_subdivision_homotopy_keeps_any_actual_subspace k _ hD
    refine ⟨W+H,?_⟩
    change z+zD+originalStandardDegreeBoundary X (n+1) (W+H)∈_
    have eq : originalStandardDegreeBoundary X (n+1) H=zD+SD+E :=
      every_iterated_actual_subdivision_homotopy_has_the_exact_genuine_boundary n k zD
    rw [other,map_add,eq]
    let q := originalStandardDegreeBoundary X (n+1) W
    have algebra : (SD+d+q)+zD+(q+(zD+SD+E))=d+E := by
      calc
        _=(SD+SD)+(zD+zD)+(q+q)+(d+E) := by ac_rfl
        _=_ := by simp only [originalRealSupportsSumTwice,zero_add]
    rw [algebra]
    exact (originalChainIn D (n+1)).add_mem hd EH

#print axioms the_same_actual_iterated_subdivision_commutes_with_every_true_singular_push
#print axioms compatible_actual_relative_classes_on_two_true_complements_glue_to_one_class_on_the_same_union_of_closed_supports
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
