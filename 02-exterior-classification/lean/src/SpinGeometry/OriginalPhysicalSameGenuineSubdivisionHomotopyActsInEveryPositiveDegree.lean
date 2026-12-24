import C30RSeatSpin.OriginalPhysicalSingularBoundariesAndContractionsInEveryActualPositiveDegree
import C30RSeatSpin.OriginalPhysicalSingularSmallChainsCarryExactlyTheOriginalSecondHomology

/-! Read the already constructed affine barycentric subdivision and its
homotopy on the same genuine singular chain complex in every positive
degree, independently of how its later open cover is chosen. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

private theorem actual_original_degree_affine_boundary_reads_the_identical_standard_faces
    {d n : ℕ} (s : C(NativeSimplex d,X)) (z : OriginalAffineChain (NativeSimplex d) (n+1)) :
    originalStandardDegreeBoundary X n (affineChainOnTheSameOriginalSingularMap s z)=
      affineChainOnTheSameOriginalSingularMap s (originalAffineBoundary _ n z) := by
  have F (v : OriginalAffineVertexTable (NativeSimplex d) (n+1)) (i : Fin (n+2)) :
      (s.comp (originalNativeAffineSimplex v)).comp (nativeFace i)=
        s.comp (originalNativeAffineSimplex (v ∘ i.succAbove)) := by
    change s.comp ((originalNativeAffineSimplex v).comp (nativeFace i))=_
    rw [original_native_affine_simplex_commutes_with_an_entire_standard_face_of_its_domain]
  have linear : (originalStandardDegreeBoundary X n).comp (affineChainOnTheSameOriginalSingularMap s)=
      (affineChainOnTheSameOriginalSingularMap s).comp (originalAffineBoundary (NativeSimplex d) n) := by
    apply Finsupp.lhom_ext
    intro v r
    have w : Finsupp.single v r=r • originalAffineGenerator v := by simp [originalAffineGenerator,Finsupp.smul_single]
    rw [w,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,affineChainOnTheSameOriginalSingularMap_generator,
      original_standard_degree_boundary_reads_the_genuine_sum_of_faces,F,originalAffineBoundary_generator,map_sum]
  exact DFunLike.congr_fun linear z

theorem the_same_actual_original_barycentric_subdivision_preserves_every_genuine_boundary
    (n : ℕ) (z : NativeChain X (n+1)) :
    originalStandardDegreeBoundary X n (originalPhysicalSingularSubdivision X (n+1) z)=
      originalPhysicalSingularSubdivision X n (originalStandardDegreeBoundary X n z) := by
  have h : (originalStandardDegreeBoundary X n).comp (originalPhysicalSingularSubdivision X (n+1))=
      (originalPhysicalSingularSubdivision X n).comp (originalStandardDegreeBoundary X n) := by
    apply Finsupp.lhom_ext
    intro s r
    have w : Finsupp.single s r=r • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
    rw [w,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,originalPhysicalSingularSubdivision_generator,
      actual_original_degree_affine_boundary_reads_the_identical_standard_faces,
      original_native_barycentric_subdivision_has_the_boundary_of_its_own_standard_parameters,
      map_sum,original_affine_chain_in_a_standard_face_composes_with_the_identical_genuine_singular_input,
      original_standard_degree_boundary_reads_the_genuine_sum_of_faces]
  exact LinearMap.congr_fun h z

theorem the_same_actual_subdivision_homotopy_has_the_exact_genuine_boundary_in_every_positive_degree
    (n : ℕ) (z : NativeChain X (n+1)) :
    originalStandardDegreeBoundary X (n+1) (originalNativeSingularSubdivisionHomotopy X (n+1) z)=
      z+originalPhysicalSingularSubdivision X (n+1) z+
        originalNativeSingularSubdivisionHomotopy X n (originalStandardDegreeBoundary X n z) := by
  have h : (originalStandardDegreeBoundary X (n+1)).comp (originalNativeSingularSubdivisionHomotopy X (n+1))=
      LinearMap.id+originalPhysicalSingularSubdivision X (n+1)+
      (originalNativeSingularSubdivisionHomotopy X n).comp (originalStandardDegreeBoundary X n) := by
    apply Finsupp.lhom_ext
    intro s r
    have w : Finsupp.single s r=r • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
    rw [w,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply,
      originalNativeSingularSubdivisionHomotopy_generator,
      actual_original_degree_affine_boundary_reads_the_identical_standard_faces,
      the_true_original_barycentric_subdivision_parameter_homotopy_has_its_actual_boundary,
      map_add,map_sum,originalAffineChainOnIdentity_keeps_the_unchanged_singular_map,
      original_affine_chain_in_a_standard_face_composes_with_the_identical_genuine_singular_input,
      originalPhysicalSingularSubdivision_generator,original_standard_degree_boundary_reads_the_genuine_sum_of_faces]
  exact LinearMap.congr_fun h z

theorem every_iterated_actual_subdivision_preserves_the_same_genuine_boundary
    (n k : ℕ) (z : NativeChain X (n+1)) :
    originalStandardDegreeBoundary X n (originalGenuineSubdivisionIterate X (n+1) k z)=
      originalGenuineSubdivisionIterate X n k (originalStandardDegreeBoundary X n z) := by
  induction k with
  | zero => rfl
  | succ k h =>
    change originalStandardDegreeBoundary X n (originalPhysicalSingularSubdivision X (n+1)
        (originalGenuineSubdivisionIterate X (n+1) k z))=
      originalPhysicalSingularSubdivision X n (originalGenuineSubdivisionIterate X n k (originalStandardDegreeBoundary X n z))
    rw [the_same_actual_original_barycentric_subdivision_preserves_every_genuine_boundary,h]

private theorem sameGenuineSubdivisionDoubleZero {n : ℕ} (z : NativeChain X n) : z+z=0 := by
  ext p
  exact (show ∀c : ZMod 2,c+c=0 by decide) _

theorem every_iterated_actual_subdivision_homotopy_has_the_exact_genuine_boundary
    (n k : ℕ) (z : NativeChain X (n+1)) :
    originalStandardDegreeBoundary X (n+1) (originalNativeIteratedSubdivisionHomotopy X (n+1) k z)=
      z+originalGenuineSubdivisionIterate X (n+1) k z+
        originalNativeIteratedSubdivisionHomotopy X n k (originalStandardDegreeBoundary X n z) := by
  induction k with
  | zero =>
    change originalStandardDegreeBoundary X (n+1) 0=z+z+0
    rw [map_zero,sameGenuineSubdivisionDoubleZero,add_zero]
  | succ k h =>
    let d := originalStandardDegreeBoundary X n z
    let S := originalGenuineSubdivisionIterate X (n+1) k z
    let T := originalGenuineSubdivisionIterate X n k d
    let F := originalPhysicalSingularSubdivision X (n+1) S
    let V := originalNativeIteratedSubdivisionHomotopy X n k d
    let R := originalNativeSingularSubdivisionHomotopy X n T
    change originalStandardDegreeBoundary X (n+1) ((originalNativeSingularSubdivisionHomotopy X (n+1)) S+
        originalNativeIteratedSubdivisionHomotopy X (n+1) k z)=z+F+(R+V)
    rw [map_add,the_same_actual_subdivision_homotopy_has_the_exact_genuine_boundary_in_every_positive_degree]
    have dS : originalStandardDegreeBoundary X n S=T :=
      every_iterated_actual_subdivision_preserves_the_same_genuine_boundary n k z
    rw [dS,h]
    change (S+F+R)+(z+S+V)=z+F+(R+V)
    calc
      _=(S+S)+(z+F+(R+V)) := by ac_rfl
      _=_ := by rw [sameGenuineSubdivisionDoubleZero,zero_add]

#print axioms the_same_actual_original_barycentric_subdivision_preserves_every_genuine_boundary
#print axioms every_iterated_actual_subdivision_homotopy_has_the_exact_genuine_boundary
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
