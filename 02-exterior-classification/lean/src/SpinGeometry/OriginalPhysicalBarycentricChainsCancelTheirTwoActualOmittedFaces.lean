import C30RSeatSpin.OriginalPhysicalSingularAffineConeUsesItsOwnTrueStandardFaces

/-! Pairwise cancellation of the actual ordered double omission, with
coefficients in F₂. It is used to construct subdivisions and compactly
supported homotopies on the linear chains inside genuine standard
simplices, not to triangulate the C30R physical carrier. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped BigOperators
noncomputable section
set_option autoImplicit false

private def swapOriginalOmittedFaces {k : ℕ} (p : Fin (k+2)×Fin (k+1)) :
    Fin (k+2)×Fin (k+1) :=
  (p.1.succAbove p.2,p.2.predAbove p.1)

private theorem swap_the_original_two_omitted_vertices_twice {k : ℕ}
    (p : Fin (k+2)×Fin (k+1)) :
    swapOriginalOmittedFaces (swapOriginalOmittedFaces p)=p := by
  have h₁ : (swapOriginalOmittedFaces (swapOriginalOmittedFaces p)).1=p.1 :=
    Fin.succAbove_succAbove_predAbove p.1 p.2
  apply Prod.ext h₁
  apply (Fin.succAbove_right_injective (p:=p.1))
  have h₂ := Fin.succAbove_succAbove_predAbove (swapOriginalOmittedFaces p).1 (swapOriginalOmittedFaces p).2
  change (swapOriginalOmittedFaces (swapOriginalOmittedFaces p)).1.succAbove
    (swapOriginalOmittedFaces (swapOriginalOmittedFaces p)).2=(swapOriginalOmittedFaces p).1 at h₂
  rwa [h₁] at h₂

private theorem no_swap_can_retain_the_first_omitted_original_vertex {k : ℕ}
    (p : Fin (k+2)×Fin (k+1)) :
    swapOriginalOmittedFaces p≠p := by
  intro h
  exact Fin.succAbove_ne p.1 p.2 (congrArg Prod.fst h)

theorem the_two_orders_of_omitting_the_same_actual_standard_vertices_cancel_in_every_mod_two_native_face_sum
    {B : Type*} [AddCommMonoid B] (inh : ∀x : B,x+x=0)
    (k : ℕ) (f : (Fin k→Fin (k+2))→B) :
    (∑ i : Fin (k+2),∑ j : Fin (k+1),f (i.succAbove ∘ j.succAbove))=0 := by
  let F (p : Fin (k+2)×Fin (k+1)) := f (p.1.succAbove ∘ p.2.succAbove)
  rw [←Fintype.sum_prod_type F]
  have same (p : Fin (k+2)×Fin (k+1)) : F (swapOriginalOmittedFaces p)=F p := by
    apply congrArg f
    funext z
    exact Fin.succAbove_succAbove_succAbove_predAbove p.1 p.2 z
  apply Finset.sum_involution (fun p _=>swapOriginalOmittedFaces p)
  · intro p _
    rw [same]
    exact inh _
  · intro p _ _
    exact no_swap_can_retain_the_first_omitted_original_vertex p
  · intro p _
    exact Finset.mem_univ _
  · intro p _
    exact swap_the_original_two_omitted_vertices_twice p

private theorem originalAffineChain_add_self_eq_zero {T : Type*} {n : ℕ}
    (x : OriginalAffineChain T n) : x+x=0 := by
  ext i
  change x i+x i=0
  have hh : ∀ a : ZMod 2,a+a=0 := by decide
  exact hh _

theorem original_native_affine_chain_boundary_of_its_own_boundary_is_zero
    {T : Type*} (n : ℕ) (z : OriginalAffineChain T (n+2)) :
    originalAffineBoundary T n (originalAffineBoundary T (n+1) z)=0 := by
  have h : (originalAffineBoundary T n).comp (originalAffineBoundary T (n+1))=0 := by
    apply Finsupp.lhom_ext
    intro v r
    have w : Finsupp.single v r=r • originalAffineGenerator v := by simp [originalAffineGenerator,Finsupp.smul_single]
    rw [w,map_smul,map_smul]
    simp only [LinearMap.zero_apply,smul_zero]
    suffices t : originalAffineBoundary T n (originalAffineBoundary T (n+1) (originalAffineGenerator v))=0 by
      simp only [LinearMap.comp_apply,t,smul_zero]
    rw [originalAffineBoundary_generator,map_sum]
    simp only [originalAffineBoundary_generator]
    exact the_two_orders_of_omitting_the_same_actual_standard_vertices_cancel_in_every_mod_two_native_face_sum
      originalAffineChain_add_self_eq_zero (n+1) (fun q=>originalAffineGenerator (v ∘ q))
  exact DFunLike.congr_fun h z

variable {T U W : Type*}

def originalAffineTableMap (f : T→U) (n : ℕ) :
    OriginalAffineChain T n→ₗ[ZMod 2] OriginalAffineChain U n :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun s=>f ∘ s)

@[simp] theorem originalAffineTableMap_generator (f : T→U) {n : ℕ} (s : OriginalAffineVertexTable T n) :
    originalAffineTableMap f n (originalAffineGenerator s)=originalAffineGenerator (f ∘ s) := by
  simp [originalAffineTableMap,originalAffineGenerator,Finsupp.mapDomain_single]

theorem original_native_affine_chain_map_preserves_the_composition_of_actual_vertex_maps
    (f : U→W) (g : T→U) (n : ℕ) (z : OriginalAffineChain T n) :
    originalAffineTableMap f n (originalAffineTableMap g n z)=originalAffineTableMap (f ∘ g) n z := by
  have h : (originalAffineTableMap f n).comp (originalAffineTableMap g n)=originalAffineTableMap (f ∘ g) n := by
    apply Finsupp.lhom_ext
    intro s r
    have w : Finsupp.single s r=r • originalAffineGenerator s := by simp [originalAffineGenerator,Finsupp.smul_single]
    rw [w,map_smul,map_smul]
    simp only [LinearMap.comp_apply,originalAffineTableMap_generator]
    rfl
  exact DFunLike.congr_fun h z

theorem original_native_affine_chain_map_preserves_every_actual_boundary
    (f : T→U) (n : ℕ) (z : OriginalAffineChain T (n+1)) :
    originalAffineBoundary U n (originalAffineTableMap f (n+1) z)=
      originalAffineTableMap f n (originalAffineBoundary T n z) := by
  have h : (originalAffineBoundary U n).comp (originalAffineTableMap f (n+1))=
      (originalAffineTableMap f n).comp (originalAffineBoundary T n) := by
    apply Finsupp.lhom_ext
    intro s r
    have w : Finsupp.single s r=r • originalAffineGenerator s := by simp [originalAffineGenerator,Finsupp.smul_single]
    rw [w,map_smul,map_smul]
    simp only [LinearMap.comp_apply,originalAffineTableMap_generator,originalAffineBoundary_generator,map_sum]
    rfl
  exact DFunLike.congr_fun h z

theorem original_native_affine_chain_map_preserves_the_cone_in_its_identical_geometry
    (f : T→U) (a : T) (n : ℕ) (z : OriginalAffineChain T n) :
    originalAffineTableMap f (n+1) (originalAffineCone a n z)=
      originalAffineCone (f a) n (originalAffineTableMap f n z) := by
  have eq : (originalAffineTableMap f (n+1)).comp (originalAffineCone a n)=
      (originalAffineCone (f a) n).comp (originalAffineTableMap f n) := by
    apply Finsupp.lhom_ext
    intro s r
    have w : Finsupp.single s r=r • originalAffineGenerator s := by simp [originalAffineGenerator,Finsupp.smul_single]
    rw [w,map_smul,map_smul]
    simp only [LinearMap.comp_apply,originalAffineTableMap_generator,originalAffineCone_generator]
    congr 3
    funext i
    exact Fin.cases rfl (fun _=>rfl) i
  exact DFunLike.congr_fun eq z

theorem the_original_affine_cone_on_one_actual_vertex_has_exactly_that_vertex_and_its_centre
    (a : T) (s : OriginalAffineVertexTable T 0) :
    originalAffineBoundary T 0 (originalAffineCone a 0 (originalAffineGenerator s))=
      originalAffineGenerator s+originalAffineGenerator (fun _ : Fin 1=>a) := by
  simp only [originalAffineCone_generator,originalAffineBoundary_generator]
  have zero : Fin.cons a s ∘ (0 : Fin 2).succAbove=s := by
    funext i
    simp
  have one : Fin.cons a s ∘ (1 : Fin 2).succAbove=(fun _ : Fin 1=>a) := by
    funext i
    fin_cases i
    rfl
  rw [Fin.sum_univ_two,zero,one]

#print axioms the_two_orders_of_omitting_the_same_actual_standard_vertices_cancel_in_every_mod_two_native_face_sum
#print axioms original_native_affine_chain_boundary_of_its_own_boundary_is_zero
#print axioms original_native_affine_chain_map_preserves_every_actual_boundary
#print axioms original_native_affine_chain_map_preserves_the_cone_in_its_identical_geometry
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
