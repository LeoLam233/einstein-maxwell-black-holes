import C30RSeatSpin.OriginalPhysicalBarycentricChainsCancelTheirTwoActualOmittedFaces

/-! Barycentric subdivision of the genuinely used ordinary singular
complex, not an assumed triangulation of the original physical carrier.
The parameter-chain is built by coning its very own subdivided boundary
to the true simplex barycenter. It commutes with degree 2 and 3
boundaries on every original continuous singular simplex. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def originalStandardSimplexBarycenter (n : ℕ) : NativeSimplex n := by
  let c : ℝ := ((n+1 : ℕ) : ℝ)⁻¹
  let e : Fin (n+1)→ℝ := fun _=>c
  let w : Fin (n+1)→₀ℝ := Finsupp.equivFunOnFinite.symm e
  have we (i : Fin (n+1)) : w i=c := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply e) i
  refine ⟨w,fun i=>?_,?_⟩
  · rw [we]
    dsimp only [c]
    positivity
  · rw [Finsupp.sum_fintype _ _ (fun _=>rfl)]
    simp only [we,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,c]
    exact mul_inv_cancel₀ (by positivity)

def originalNativeStandardSubdivision :
    (n : ℕ) → OriginalAffineChain (NativeSimplex n) n
  | 0 => originalAffineGenerator (fun i : Fin 1=>StdSimplex.single i)
  | n+1 => originalAffineCone (originalStandardSimplexBarycenter (n+1)) n
      (∑ i : Fin (n+2),originalAffineTableMap (nativeFace i) n (originalNativeStandardSubdivision n))

theorem original_native_barycentric_subdivision_has_the_boundary_of_its_own_standard_parameters
    (n : ℕ) :
    originalAffineBoundary (NativeSimplex (n+1)) n (originalNativeStandardSubdivision (n+1))=
      ∑ i : Fin (n+2),originalAffineTableMap (nativeFace i) n (originalNativeStandardSubdivision n) := by
  induction n with
  | zero =>
    let c := originalStandardSimplexBarycenter 1
    let v (i : Fin 2) : OriginalAffineVertexTable (NativeSimplex 1) 0 :=
      fun j=>nativeFace i (StdSimplex.single j)
    change originalAffineBoundary _ 0 (originalAffineCone c 0
      (∑ i : Fin 2,originalAffineTableMap (nativeFace i) 0
        (originalAffineGenerator (fun j : Fin 1=>StdSimplex.single j))))=_
    simp only [originalNativeStandardSubdivision,originalAffineTableMap_generator,Fin.sum_univ_two,map_add]
    rw [Fin.sum_univ_two]
    change originalAffineBoundary _ 0 (originalAffineCone c 0 (originalAffineGenerator (v 0)))+
      originalAffineBoundary _ 0 (originalAffineCone c 0 (originalAffineGenerator (v 1)))=
        originalAffineGenerator (v 0)+originalAffineGenerator (v 1)
    rw [the_original_affine_cone_on_one_actual_vertex_has_exactly_that_vertex_and_its_centre,
      the_original_affine_cone_on_one_actual_vertex_has_exactly_that_vertex_and_its_centre]
    have dd : ∀ x : OriginalAffineChain (NativeSimplex 1) 0,x+x=0 := by
      intro x
      ext j
      change x j+x j=0
      have h : ∀ b : ZMod 2,b+b=0 := by decide
      exact h _
    calc
      _=(originalAffineGenerator (v 0)+originalAffineGenerator (v 1))+
          (originalAffineGenerator (fun _ : Fin 1=>c)+originalAffineGenerator (fun _ : Fin 1=>c)) := by
        ac_rfl
      _=_ := by rw [dd,add_zero]
  | succ n ih =>
    let K : OriginalAffineChain (NativeSimplex (n+2)) (n+1) :=
      ∑ i : Fin (n+3),originalAffineTableMap (nativeFace i) (n+1) (originalNativeStandardSubdivision (n+1))
    change originalAffineBoundary _ (n+1)
      (originalAffineCone (originalStandardSimplexBarycenter (n+2)) (n+1) K)=K
    rw [original_native_mod_two_cone_boundary_is_the_same_chain_plus_the_cone_on_its_own_boundary]
    have Z : originalAffineBoundary (NativeSimplex (n+2)) n K=0 := by
      change originalAffineBoundary _ n
        (∑ i : Fin (n+3),originalAffineTableMap (nativeFace i) (n+1) (originalNativeStandardSubdivision (n+1)))=0
      rw [map_sum]
      calc
        _=∑ i : Fin (n+3),∑ j : Fin (n+2),
            originalAffineTableMap (StdSimplex.map (i.succAbove ∘ j.succAbove)) n
              (originalNativeStandardSubdivision n) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [original_native_affine_chain_map_preserves_every_actual_boundary,ih,map_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [original_native_affine_chain_map_preserves_the_composition_of_actual_vertex_maps]
          have comp : (nativeFace i ∘ nativeFace j)=StdSimplex.map (i.succAbove ∘ j.succAbove) := by
            funext y
            exact (StdSimplex.map_comp y j.succAbove i.succAbove).symm
          rw [comp]
        _=0 := by
          apply the_two_orders_of_omitting_the_same_actual_standard_vertices_cancel_in_every_mod_two_native_face_sum
            (B:=OriginalAffineChain (NativeSimplex (n+2)) n) (k:=n+1)
            (f:=fun r=>originalAffineTableMap (StdSimplex.map r) n (originalNativeStandardSubdivision n))
          intro x
          ext t
          change x t+x t=0
          have a : ∀ y : ZMod 2,y+y=0 := by decide
          exact a _
    rw [Z,map_zero,add_zero]

section
variable {X : Type*} [TopologicalSpace X]

theorem original_affine_chain_in_a_standard_face_composes_with_the_identical_genuine_singular_input
    {d n : ℕ} (s : C(NativeSimplex (d+1),X)) (i : Fin (d+2))
    (z : OriginalAffineChain (NativeSimplex d) n) :
    affineChainOnTheSameOriginalSingularMap s (originalAffineTableMap (nativeFace i) n z)=
      affineChainOnTheSameOriginalSingularMap (s.comp (nativeFace i)) z := by
  have a : (affineChainOnTheSameOriginalSingularMap s).comp (originalAffineTableMap (nativeFace i) n)=
      affineChainOnTheSameOriginalSingularMap (s.comp (nativeFace i)) := by
    apply Finsupp.lhom_ext
    intro v r
    have w : Finsupp.single v r=r • originalAffineGenerator v := by simp [originalAffineGenerator,Finsupp.smul_single]
    rw [w,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,originalAffineTableMap_generator,
      affineChainOnTheSameOriginalSingularMap_generator,ContinuousMap.comp_assoc,
      original_native_affine_simplex_commutes_with_an_entire_standard_face_of_its_range]
    rfl
  exact DFunLike.congr_fun a z

def originalPhysicalSingularSubdivision (X : Type*) [TopologicalSpace X] (n : ℕ) :
    NativeChain X n →ₗ[ZMod 2] NativeChain X n :=
  Finsupp.lsum (ZMod 2) (fun s=>LinearMap.toSpanSingleton (ZMod 2) _
    (affineChainOnTheSameOriginalSingularMap s (originalNativeStandardSubdivision n)))

@[simp] theorem originalPhysicalSingularSubdivision_generator {n : ℕ} (s : C(NativeSimplex n,X)) :
    originalPhysicalSingularSubdivision X n (nativeGenerator s)=
      affineChainOnTheSameOriginalSingularMap s (originalNativeStandardSubdivision n) := by
  rw [originalPhysicalSingularSubdivision,nativeGenerator,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]

private theorem actualF2SingularChain_sub_eq_add {n : ℕ} (x y : NativeChain X n) :
    x-y=x+y := by
  have h : -y=y := by
    ext t
    change -(y t)=y t
    have all : ∀ q : ZMod 2,-q=q := by decide
    exact all _
  rw [sub_eq_add_neg,h]

theorem original_physical_barycentric_subdivision_commutes_with_the_actual_original_triangle_boundary
    (z : NativeChain X 2) :
    nativeDel2 X (originalPhysicalSingularSubdivision X 2 z)=
      originalPhysicalSingularSubdivision X 1 (nativeDel2 X z) := by
  have h : (nativeDel2 X).comp (originalPhysicalSingularSubdivision X 2)=
      (originalPhysicalSingularSubdivision X 1).comp (nativeDel2 X) := by
    apply Finsupp.lhom_ext
    intro s r
    have w : Finsupp.single s r=r • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
    rw [w,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,originalPhysicalSingularSubdivision_generator,
      original_native_singular_triangle_affine_chain_boundary_is_the_identical_two_boundary,
      original_native_barycentric_subdivision_has_the_boundary_of_its_own_standard_parameters,
      map_sum,original_affine_chain_in_a_standard_face_composes_with_the_identical_genuine_singular_input,
      nativeDel2_on_pointed_simplex,map_sub,map_add,actualF2SingularChain_sub_eq_add]
    rw [Fin.sum_univ_three]
    change
      (affineChainOnTheSameOriginalSingularMap (s.comp (singularTriangleFace 0)) (originalNativeStandardSubdivision 1))+
      (affineChainOnTheSameOriginalSingularMap (s.comp (singularTriangleFace 1)) (originalNativeStandardSubdivision 1))+
      (affineChainOnTheSameOriginalSingularMap (s.comp (singularTriangleFace 2)) (originalNativeStandardSubdivision 1))=_
    ac_rfl
  exact DFunLike.congr_fun h z

theorem original_physical_barycentric_subdivision_commutes_with_the_actual_original_tetrahedron_boundary
    (z : NativeChain X 3) :
    nativeDel3 X (originalPhysicalSingularSubdivision X 3 z)=
      originalPhysicalSingularSubdivision X 2 (nativeDel3 X z) := by
  have h : (nativeDel3 X).comp (originalPhysicalSingularSubdivision X 3)=
      (originalPhysicalSingularSubdivision X 2).comp (nativeDel3 X) := by
    apply Finsupp.lhom_ext
    intro s r
    have w : Finsupp.single s r=r • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
    rw [w,map_smul,map_smul]
    congr 1
    simp only [LinearMap.comp_apply,originalPhysicalSingularSubdivision_generator,
      original_native_singular_tetrahedron_affine_chain_boundary_is_the_identical_three_boundary,
      original_native_barycentric_subdivision_has_the_boundary_of_its_own_standard_parameters,
      map_sum,original_affine_chain_in_a_standard_face_composes_with_the_identical_genuine_singular_input,
      nativeDel3_on_pointed_simplex,map_sub,map_add,actualF2SingularChain_sub_eq_add]
    rw [Fin.sum_univ_four]
  exact DFunLike.congr_fun h z

end
#print axioms original_native_barycentric_subdivision_has_the_boundary_of_its_own_standard_parameters
#print axioms original_physical_barycentric_subdivision_commutes_with_the_actual_original_triangle_boundary
#print axioms original_physical_barycentric_subdivision_commutes_with_the_actual_original_tetrahedron_boundary
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
