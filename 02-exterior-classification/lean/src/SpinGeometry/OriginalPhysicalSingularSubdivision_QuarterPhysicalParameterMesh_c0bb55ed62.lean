import C30RSeatSpin.OriginalPhysicalSingularBarycentricSubdivisionHasItsOwnAffineChainHomotopy
import C30RSeatSpin.NestedContraction

/-! The genuine parameter chain of the barycentric subdivision is
exactly the sum of the ordered flags of nonempty actual standard faces.
Reading those vertices in any original three-dimensional parameter
realization, its own 3/4 mesh bound is therefore paid by the already
verified nested physical barycenter estimate. No geometry of the image
of a singular map is assumed. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Convexity
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {n m : ℕ}

def originalNativeMeanOfFace (t : Finset (Fin (n+1))) (ht : t.Nonempty) : NativeSimplex n := by
  let c : ℝ := (t.card:ℝ)⁻¹
  let w : Fin (n+1)→₀ℝ := ∑k∈t,Finsupp.single k c
  have v (i : Fin (n+1)) : w i=if i∈t then c else 0 := by
    let L : (Fin (n+1)→₀ℝ)→ₗ[ℝ]ℝ := Finsupp.lapply i
    change L (∑k∈t,Finsupp.single k c)=_
    rw [map_sum]
    change (∑k∈t,(Finsupp.single k c) i)=_
    simp only [Finsupp.single_apply,Finset.sum_ite_eq']
  refine ⟨w,fun i=>?_,?_⟩
  · rw [v]
    split
    · positivity
    · exact le_rfl
  · rw [Finsupp.sum_fintype _ _ (fun _=>rfl)]
    simp only [v,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,c]
    exact mul_inv_cancel₀ (by exact_mod_cast (Finset.card_pos.mpr ht).ne')

theorem original_native_mean_of_face_weights (t : Finset (Fin (n+1))) (ht : t.Nonempty) (i : Fin (n+1)) :
    (originalNativeMeanOfFace t ht).weights i=if i∈t then (t.card:ℝ)⁻¹ else 0 := by
  let L : (Fin (n+1)→₀ℝ)→ₗ[ℝ]ℝ := Finsupp.lapply i
  change L (∑k∈t,Finsupp.single k ((t.card:ℝ)⁻¹))=_
  rw [map_sum]
  change (∑k∈t,(Finsupp.single k ((t.card:ℝ)⁻¹)) i)=_
  simp only [Finsupp.single_apply,Finset.sum_ite_eq']

theorem original_native_mean_of_face_full_is_the_same_actual_standard_barycenter (n : ℕ) :
    originalNativeMeanOfFace (Finset.univ : Finset (Fin (n+1))) Finset.univ_nonempty=
      originalStandardSimplexBarycenter n := by
  classical
  apply StdSimplex.ext
  ext i
  rw [original_native_mean_of_face_weights,ite_eq_left (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  change ((n+1 : ℕ) : ℝ)⁻¹ =
    (Finsupp.equivFunOnFinite.symm (fun _ : Fin (n+1)=>((n+1 : ℕ) : ℝ)⁻¹) : Fin (n+1)→₀ℝ) i
  exact (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun _ : Fin (n+1)=>((n+1 : ℕ) : ℝ)⁻¹)) i).symm

theorem original_native_mean_of_one_vertex_is_the_same_actual_standard_vertex
    (i : Fin (n+1)) :
    originalNativeMeanOfFace ({i}:Finset (Fin (n+1))) (by simp)=StdSimplex.single i := by
  apply StdSimplex.ext
  ext j
  change (originalNativeMeanOfFace {i} (by simp)).weights j=(Finsupp.single i 1) j
  simp [original_native_mean_of_face_weights,Finsupp.single_apply,eq_comm]

theorem original_native_mean_in_any_actual_standard_face_is_the_same_mapped_mean
    (t : Finset (Fin (n+1))) (ht : t.Nonempty) (r : Fin (n+1)→Fin (m+1))
    (inj : Injective r) :
    (originalNativeMeanOfFace t ht).map r=
      originalNativeMeanOfFace (t.image r) (ht.image r) := by
  classical
  apply StdSimplex.ext
  let L : (Fin (n+1)→₀ℝ)→ₗ[ℝ](Fin (m+1)→₀ℝ) := Finsupp.lmapDomain ℝ ℝ r
  change L (∑i∈t,Finsupp.single i ((t.card:ℝ)⁻¹))=
    ∑k∈t.image r,Finsupp.single k (((t.image r).card:ℝ)⁻¹)
  rw [map_sum,Finset.card_image_of_injective _ inj,Finset.sum_image inj.injOn]
  simp only [L,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

def OriginalNativeSubdivisionFlagIndex : ℕ→Type
  | 0 => Unit
  | n+1 => Fin (n+2)×OriginalNativeSubdivisionFlagIndex n

instance originalNativeSubdivisionFlagIndex_fintype (n : ℕ) : Fintype (OriginalNativeSubdivisionFlagIndex n) :=
  match n with
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    letI : Fintype (OriginalNativeSubdivisionFlagIndex n) := originalNativeSubdivisionFlagIndex_fintype n
    inferInstanceAs (Fintype (Fin (n+2)×OriginalNativeSubdivisionFlagIndex n))

def originalNativeSubdivisionFlagFace :
    (n : ℕ)→OriginalNativeSubdivisionFlagIndex n→Fin (n+1)→Finset (Fin (n+1))
  | 0, _ => fun i=>{i}
  | n+1,g => Fin.cons Finset.univ
      (fun j=>(originalNativeSubdivisionFlagFace n g.2 j).image g.1.succAbove)

def originalNativeSubdivisionFlagVertex :
    (n : ℕ)→OriginalNativeSubdivisionFlagIndex n→OriginalAffineVertexTable (NativeSimplex n) n
  | 0,_ => fun j=>StdSimplex.single j
  | n+1,g => Fin.cons (originalStandardSimplexBarycenter (n+1))
      (fun j=>nativeFace g.1 (originalNativeSubdivisionFlagVertex n g.2 j))

theorem the_actual_standard_flag_faces_are_all_nonempty
    (n : ℕ) (g : OriginalNativeSubdivisionFlagIndex n) (i : Fin (n+1)) :
    (originalNativeSubdivisionFlagFace n g i).Nonempty := by
  induction n with
  | zero => exact Finset.singleton_nonempty _
  | succ n h =>
    refine Fin.cases ?_ (fun j=>?_) i
    · exact Finset.univ_nonempty
    · exact (h g.2 j).image g.1.succAbove

theorem two_faces_of_one_actual_standard_flag_are_nested
    (n : ℕ) (g : OriginalNativeSubdivisionFlagIndex n) (i j : Fin (n+1)) :
    originalNativeSubdivisionFlagFace n g i⊆originalNativeSubdivisionFlagFace n g j ∨
      originalNativeSubdivisionFlagFace n g j⊆originalNativeSubdivisionFlagFace n g i := by
  induction n with
  | zero =>
    have same : i=j := by
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      omega
    subst j
    exact Or.inl (Finset.Subset.rfl)
  | succ n h =>
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact Or.inr (Finset.subset_univ _)
    · refine Fin.cases ?_ (fun j' => ?_) j
      · exact Or.inl (Finset.subset_univ _)
      · rcases h g.2 i' j' with h|h
        · exact Or.inl (Finset.image_subset_image h)
        · exact Or.inr (Finset.image_subset_image h)

theorem the_vertices_of_the_actual_subdivision_flag_are_the_barycenters_of_its_own_nested_faces
    (n : ℕ) (g : OriginalNativeSubdivisionFlagIndex n) (i : Fin (n+1)) :
    originalNativeSubdivisionFlagVertex n g i=
      originalNativeMeanOfFace (originalNativeSubdivisionFlagFace n g i)
        (the_actual_standard_flag_faces_are_all_nonempty n g i) := by
  induction n with
  | zero => exact (original_native_mean_of_one_vertex_is_the_same_actual_standard_vertex i).symm
  | succ n h =>
    refine Fin.cases ?_ (fun j=>?_) i
    · exact (original_native_mean_of_face_full_is_the_same_actual_standard_barycenter _).symm
    · change (originalNativeSubdivisionFlagVertex n g.2 j).map g.1.succAbove=
        originalNativeMeanOfFace ((originalNativeSubdivisionFlagFace n g.2 j).image g.1.succAbove) _
      rw [h]
      exact original_native_mean_in_any_actual_standard_face_is_the_same_mapped_mean _ _ _ Fin.succAbove_right_injective

theorem the_verified_original_singular_subdivision_is_the_sum_of_the_actual_standard_geometric_flags
    (n : ℕ) :
    originalNativeStandardSubdivision n=
      ∑g : OriginalNativeSubdivisionFlagIndex n,originalAffineGenerator (originalNativeSubdivisionFlagVertex n g) := by
  induction n with
  | zero =>
    change originalAffineGenerator (fun i : Fin 1=>StdSimplex.single i)=
      ∑g : Unit,originalAffineGenerator (originalNativeSubdivisionFlagVertex 0 g)
    simp [originalNativeSubdivisionFlagVertex]
  | succ n h =>
    change originalAffineCone (originalStandardSimplexBarycenter (n+1)) n
      (∑i : Fin (n+2),originalAffineTableMap (nativeFace i) n (originalNativeStandardSubdivision n))=
        ∑g : Fin (n+2)×OriginalNativeSubdivisionFlagIndex n,
          originalAffineGenerator (originalNativeSubdivisionFlagVertex (n+1) g)
    rw [h,Fintype.sum_prod_type]
    simp only [map_sum,originalAffineTableMap_generator,originalAffineCone_generator]
    rfl

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def originalNativeSimplexPhysicalRead (p : Fin (n+1)→V) (w : NativeSimplex n) : V :=
  ∑ i,w.weights i • p i

theorem original_native_mean_vertex_is_the_actual_average_physical_read
    (p : Fin (n+1)→V) (t : Finset (Fin (n+1))) (ht : t.Nonempty) :
    originalNativeSimplexPhysicalRead p (originalNativeMeanOfFace t ht)=actualSpinFinitePhysicalMeshBarycenter p t := by
  unfold originalNativeSimplexPhysicalRead actualSpinFinitePhysicalMeshBarycenter
  simp only [original_native_mean_of_face_weights,ite_smul,zero_smul,←Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.smul_sum]

theorem each_true_genuine_barycentric_subdivision_flag_in_dimension_at_most_three_contracts_its_entire_actual_vertex_mesh
    (n : ℕ) (hn : n≤3) (p : Fin (n+1)→V) (D : ℝ) (d₀ : 0≤D)
    (s : ∀ i j,‖p i-p j‖≤D)
    (g : OriginalNativeSubdivisionFlagIndex n) (i j : Fin (n+1)) :
    ‖originalNativeSimplexPhysicalRead p (originalNativeSubdivisionFlagVertex n g i)-
      originalNativeSimplexPhysicalRead p (originalNativeSubdivisionFlagVertex n g j)‖≤(3/4:ℝ)*D := by
  let S := originalNativeSubdivisionFlagFace n g i
  let T := originalNativeSubdivisionFlagFace n g j
  have card (a : Finset (Fin (n+1))) : a.card≤4 :=
    (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; omega)
  rw [the_vertices_of_the_actual_subdivision_flag_are_the_barycenters_of_its_own_nested_faces,
    the_vertices_of_the_actual_subdivision_flag_are_the_barycenters_of_its_own_nested_faces,
    original_native_mean_vertex_is_the_actual_average_physical_read,original_native_mean_vertex_is_the_actual_average_physical_read]
  change ‖actualSpinFinitePhysicalMeshBarycenter p S-actualSpinFinitePhysicalMeshBarycenter p T‖≤_
  rcases two_faces_of_one_actual_standard_flag_are_nested n g i j with h|h
  · rw [norm_sub_rev]
    exact actual_spin_each_real_nested_face_pair_in_a_native_tetrahedron_contracts_the_actual_mesh_size_by_three_quarters p S T
      (the_actual_standard_flag_faces_are_all_nonempty _ _ _) h (card T) D d₀ (fun a _ b _=>s a b)
  · exact actual_spin_each_real_nested_face_pair_in_a_native_tetrahedron_contracts_the_actual_mesh_size_by_three_quarters p T S
      (the_actual_standard_flag_faces_are_all_nonempty _ _ _) h (card S) D d₀ (fun a _ b _=>s a b)

end

#print axioms the_verified_original_singular_subdivision_is_the_sum_of_the_actual_standard_geometric_flags
#print axioms each_true_genuine_barycentric_subdivision_flag_in_dimension_at_most_three_contracts_its_entire_actual_vertex_mesh
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
