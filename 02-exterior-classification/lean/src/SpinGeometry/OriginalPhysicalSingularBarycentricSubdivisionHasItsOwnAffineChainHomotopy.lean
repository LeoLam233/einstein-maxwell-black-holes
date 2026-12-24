import C30RSeatSpin.OriginalPhysicalSingularBarycentricSubdivisionCommutesWithActualTwoAndThreeBoundaries

/-! A cofinal small-chain tool on the ordinary singular complex. The
homotopy from the identity to the true barycentric subdivision is
constructed inside each actual standard simplex and then composed with
the same singular map. In characteristic two all sign pairs are exact.
There is no topological assumption on the image or its dimensions. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped BigOperators
noncomputable section
set_option autoImplicit false

def originalNativeStandardIdentityChain (n : ℕ) : OriginalAffineChain (NativeSimplex n) n :=
  originalAffineGenerator (fun i=>StdSimplex.single i)

private theorem originalNativeStandardIdentityChain_boundary (n : ℕ) :
    originalAffineBoundary (NativeSimplex (n+1)) n (originalNativeStandardIdentityChain (n+1))=
      ∑ i : Fin (n+2),originalAffineTableMap (nativeFace i) n (originalNativeStandardIdentityChain n) := by
  simp only [originalNativeStandardIdentityChain,originalAffineBoundary_generator,originalAffineTableMap_generator]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg originalAffineGenerator
  funext j
  change StdSimplex.single (i.succAbove j)=nativeFace i (StdSimplex.single j)
  exact (StdSimplex.map_single j i.succAbove).symm

def originalNativeStandardSubdivisionHomotopy :
    (n : ℕ) → OriginalAffineChain (NativeSimplex n) (n+1)
  | 0 => 0
  | n+1 => originalAffineCone (originalStandardSimplexBarycenter (n+1)) (n+1)
      (originalNativeStandardIdentityChain (n+1)+originalNativeStandardSubdivision (n+1)+
        (∑ i : Fin (n+2),originalAffineTableMap (nativeFace i) (n+1)
          (originalNativeStandardSubdivisionHomotopy n)))

private theorem twice_is_zero_for_original_affine_chains {X : Type*} {n : ℕ}
    (z : OriginalAffineChain X n) : z+z=0 := by
  ext t
  change z t+z t=0
  have h : ∀ b : ZMod 2,b+b=0 := by decide
  exact h _

theorem the_true_original_barycentric_subdivision_parameter_homotopy_has_its_actual_boundary
    (n : ℕ) :
    originalAffineBoundary (NativeSimplex (n+1)) (n+1) (originalNativeStandardSubdivisionHomotopy (n+1))=
      originalNativeStandardIdentityChain (n+1)+originalNativeStandardSubdivision (n+1)+
        (∑ i : Fin (n+2),originalAffineTableMap (nativeFace i) (n+1)
          (originalNativeStandardSubdivisionHomotopy n)) := by
  induction n with
  | zero =>
    let U := originalNativeStandardIdentityChain 1+originalNativeStandardSubdivision 1+
      (∑ i : Fin 2,originalAffineTableMap (nativeFace i) 1 (originalNativeStandardSubdivisionHomotopy 0))
    change originalAffineBoundary _ 1 (originalAffineCone (originalStandardSimplexBarycenter 1) 1 U)=U
    rw [original_native_mod_two_cone_boundary_is_the_same_chain_plus_the_cone_on_its_own_boundary]
    have z : originalAffineBoundary _ 0 U=0 := by
      change originalAffineBoundary (NativeSimplex 1) 0
        (originalNativeStandardIdentityChain 1+originalNativeStandardSubdivision 1+
          (∑ i : Fin 2,originalAffineTableMap (nativeFace i) 1 0))=0
      simp only [map_zero,Finset.sum_const_zero,add_zero,map_add,
        originalNativeStandardIdentityChain_boundary,
        original_native_barycentric_subdivision_has_the_boundary_of_its_own_standard_parameters]
      rw [show originalNativeStandardSubdivision 0=originalNativeStandardIdentityChain 0 from rfl,
        twice_is_zero_for_original_affine_chains]
    rw [z,map_zero,add_zero]
  | succ n ih =>
    let K : OriginalAffineChain (NativeSimplex (n+2)) (n+2) :=
      originalNativeStandardIdentityChain (n+2)+originalNativeStandardSubdivision (n+2)+
        (∑ i : Fin (n+3),originalAffineTableMap (nativeFace i) (n+2)
          (originalNativeStandardSubdivisionHomotopy (n+1)))
    change originalAffineBoundary _ (n+2)
      (originalAffineCone (originalStandardSimplexBarycenter (n+2)) (n+2) K)=K
    rw [original_native_mod_two_cone_boundary_is_the_same_chain_plus_the_cone_on_its_own_boundary]
    have h : originalAffineBoundary (NativeSimplex (n+2)) (n+1) K=0 := by
      let A := ∑ i : Fin (n+3),originalAffineTableMap (nativeFace i) (n+1) (originalNativeStandardIdentityChain (n+1))
      let B := ∑ i : Fin (n+3),originalAffineTableMap (nativeFace i) (n+1) (originalNativeStandardSubdivision (n+1))
      let C := ∑ i : Fin (n+3),∑ j : Fin (n+2),
        originalAffineTableMap (nativeFace i ∘ nativeFace j) (n+1) (originalNativeStandardSubdivisionHomotopy n)
      have cc : C=0 := by
        change (∑ i : Fin (n+3),∑ j : Fin (n+2),
          originalAffineTableMap (nativeFace i ∘ nativeFace j) (n+1) (originalNativeStandardSubdivisionHomotopy n))=0
        have F (i : Fin (n+3)) (j : Fin (n+2)) :
            (nativeFace i ∘ nativeFace j)=StdSimplex.map (R:=ℝ) (i.succAbove ∘ j.succAbove) := by
          funext w
          exact (StdSimplex.map_comp w j.succAbove i.succAbove).symm
        simp only [F]
        exact the_two_orders_of_omitting_the_same_actual_standard_vertices_cancel_in_every_mod_two_native_face_sum
          twice_is_zero_for_original_affine_chains (n+1)
          (fun r=>originalAffineTableMap (StdSimplex.map r) (n+1) (originalNativeStandardSubdivisionHomotopy n))
      have E : originalAffineBoundary (NativeSimplex (n+2)) (n+1)
            (∑ i : Fin (n+3),originalAffineTableMap (nativeFace i) (n+2)
              (originalNativeStandardSubdivisionHomotopy (n+1)))=A+B+C := by
        rw [map_sum]
        have s (i : Fin (n+3)) : originalAffineBoundary (NativeSimplex (n+2)) (n+1)
              (originalAffineTableMap (nativeFace i) (n+2) (originalNativeStandardSubdivisionHomotopy (n+1)))=
            originalAffineTableMap (nativeFace i) (n+1) (originalNativeStandardIdentityChain (n+1))+
            originalAffineTableMap (nativeFace i) (n+1) (originalNativeStandardSubdivision (n+1))+
              ∑ j : Fin (n+2),originalAffineTableMap (nativeFace i ∘ nativeFace j) (n+1)
                (originalNativeStandardSubdivisionHomotopy n) := by
          rw [original_native_affine_chain_map_preserves_every_actual_boundary,ih,map_add,map_add,map_sum]
          simp only [original_native_affine_chain_map_preserves_the_composition_of_actual_vertex_maps]
        simp only [s,Finset.sum_add_distrib]
        rfl
      change originalAffineBoundary _ (n+1)
        (originalNativeStandardIdentityChain (n+2)+originalNativeStandardSubdivision (n+2)+
          (∑ i : Fin (n+3),originalAffineTableMap (nativeFace i) (n+2)
            (originalNativeStandardSubdivisionHomotopy (n+1))))=0
      rw [map_add,map_add,originalNativeStandardIdentityChain_boundary,
        original_native_barycentric_subdivision_has_the_boundary_of_its_own_standard_parameters,E,cc,add_zero]
      exact twice_is_zero_for_original_affine_chains (A+B)
    rw [h,map_zero,add_zero]

section
variable {X : Type*} [TopologicalSpace X]

def originalNativeSingularSubdivisionHomotopy (X : Type*) [TopologicalSpace X] (n : ℕ) :
    NativeChain X n→ₗ[ZMod 2]NativeChain X (n+1) :=
  Finsupp.lsum (ZMod 2) (fun s=>LinearMap.toSpanSingleton (ZMod 2) _
    (affineChainOnTheSameOriginalSingularMap s (originalNativeStandardSubdivisionHomotopy n)))

@[simp] theorem originalNativeSingularSubdivisionHomotopy_generator {n : ℕ} (s : C(NativeSimplex n,X)) :
    originalNativeSingularSubdivisionHomotopy X n (nativeGenerator s)=
      affineChainOnTheSameOriginalSingularMap s (originalNativeStandardSubdivisionHomotopy n) := by
  rw [originalNativeSingularSubdivisionHomotopy,nativeGenerator,Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply_one]

@[simp] theorem originalAffineChainOnIdentity_keeps_the_unchanged_singular_map {n : ℕ}
    (s : C(NativeSimplex n,X)) :
    affineChainOnTheSameOriginalSingularMap s (originalNativeStandardIdentityChain n)=nativeGenerator s := by
  rw [originalNativeStandardIdentityChain,affineChainOnTheSameOriginalSingularMap_generator,
    original_native_affine_simplex_is_identity_for_the_original_standard_vertices,ContinuousMap.comp_id]

theorem the_actual_standard_parameter_subdivision_homotopy_is_the_identity_plus_subdivision_on_the_original_degree_two_chains
    (z : NativeChain X 2) :
    nativeDel3 X (originalNativeSingularSubdivisionHomotopy X 2 z)=
      z+originalPhysicalSingularSubdivision X 2 z+originalNativeSingularSubdivisionHomotopy X 1 (nativeDel2 X z) := by
  have h : (nativeDel3 X).comp (originalNativeSingularSubdivisionHomotopy X 2)=
      LinearMap.id+originalPhysicalSingularSubdivision X 2+
        (originalNativeSingularSubdivisionHomotopy X 1).comp (nativeDel2 X) := by
    apply Finsupp.lhom_ext
    intro s r
    have w : Finsupp.single s r=r • nativeGenerator s := by simp [nativeGenerator,Finsupp.smul_single]
    rw [w,map_smul,map_smul]
    congr 1
    have minus (x y : NativeChain X 2) : x-y=x+y := by
      have h : -y=y := by
        ext t
        change -(y t)=y t
        have h₂ : ∀ v : ZMod 2,-v=v := by decide
        exact h₂ _
      rw [sub_eq_add_neg,h]
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.id_apply,
      originalNativeSingularSubdivisionHomotopy_generator,
      original_native_singular_tetrahedron_affine_chain_boundary_is_the_identical_three_boundary,
      the_true_original_barycentric_subdivision_parameter_homotopy_has_its_actual_boundary,
      map_add,map_sum,originalAffineChainOnIdentity_keeps_the_unchanged_singular_map,
      original_affine_chain_in_a_standard_face_composes_with_the_identical_genuine_singular_input,
      originalPhysicalSingularSubdivision_generator,nativeDel2_on_pointed_simplex,map_sub,minus]
    rw [Fin.sum_univ_three]
    have f (i : Fin 3) : nativeFace (n:=1) i=singularTriangleFace i := rfl
    simp only [f]
    ac_rfl
  exact DFunLike.congr_fun h z

/-- Actual small-chain submodule for a topological open cover. Openness
is used for eventual smallness, not to prove that the homotopy stays
inside the cube in which its original singular map already lies. -/
def originalSmallSingularChains {I : Type*} (U : I→Set X) (n : ℕ) : Submodule (ZMod 2) (NativeChain X n) :=
  Submodule.span (ZMod 2) {c | ∃s : C(NativeSimplex n,X),(∃i,range s⊆U i) ∧ c=nativeGenerator s}

theorem every_affine_chain_under_one_actual_small_original_singular_parameter_stays_small
    {I : Type*} (U : I→Set X) {d n : ℕ} (s : C(NativeSimplex d,X)) (i : I)
    (hs : range s⊆U i) (z : OriginalAffineChain (NativeSimplex d) n) :
    affineChainOnTheSameOriginalSingularMap s z∈originalSmallSingularChains U n := by
  let L : OriginalAffineChain (NativeSimplex d) n→ₗ[ZMod 2] originalSmallSingularChains U n :=
    Finsupp.lsum (ZMod 2) (fun v=>LinearMap.toSpanSingleton _ _
      ⟨nativeGenerator (s.comp (originalNativeAffineSimplex v)),
        Submodule.subset_span ⟨s.comp (originalNativeAffineSimplex v),
          ⟨i,fun y ⟨x,h⟩=>hs ⟨originalNativeAffineSimplex v x,h⟩⟩,rfl⟩⟩)
  have eq : (originalSmallSingularChains U n).subtype.comp L=affineChainOnTheSameOriginalSingularMap s := by
    apply Finsupp.lhom_ext
    intro v r
    have w : Finsupp.single v r=r • originalAffineGenerator v := by simp [originalAffineGenerator,Finsupp.smul_single]
    rw [w,map_smul,map_smul]
    congr 1
    change ((originalSmallSingularChains U n).subtype) (L (originalAffineGenerator v))=_
    rw [affineChainOnTheSameOriginalSingularMap_generator]
    change ((Finsupp.lsum _ _) (Finsupp.single v 1) : originalSmallSingularChains U n).val=_
    rw [Finsupp.lsum_single,LinearMap.toSpanSingleton_apply_one]
  exact DFunLike.congr_fun eq z ▸ (L z).property

end
#print axioms the_true_original_barycentric_subdivision_parameter_homotopy_has_its_actual_boundary
#print axioms the_actual_standard_parameter_subdivision_homotopy_is_the_identity_plus_subdivision_on_the_original_degree_two_chains
#print axioms every_affine_chain_under_one_actual_small_original_singular_parameter_stays_small
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
