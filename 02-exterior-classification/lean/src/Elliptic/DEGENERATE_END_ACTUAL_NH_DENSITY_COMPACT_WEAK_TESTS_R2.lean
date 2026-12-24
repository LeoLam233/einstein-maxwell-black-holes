import TOD4_DEGENERATE_END_ACTUAL_NH_GALERKIN_ZERO_ROW_R3

/-! The genuine normalized Galerkin family is kept in one
compact L² candidate set. Closed tests are continuous linear
functionals of the same v (the derivative has been moved onto
the smooth test). Their finite realizations give one solution. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

theorem actualNH_same_compact_density_candidates_have_common_weak_solution
    {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) (Kc : IsCompact K)
    (test : ι→X→L[ℝ]ℝ)
    (finite : ∀ t : Finset ι,∃ v∈K,∀ i∈t,test i v=0) :
    ∃ v∈K,∀ i,test i v=0 := by
  classical
  by_contra! no
  let O := fun i : ι=>{x : X|test i x≠0}
  have Oopen (i : ι) : IsOpen (O i) := by
    exact (isOpen_ne (x:=(0:ℝ))).preimage (test i).continuous
  have covers : K⊆⋃ i,O i := by
    intro x X
    obtain ⟨i,I⟩ := no x X
    exact mem_iUnion.mpr ⟨i,I⟩
  obtain ⟨t,T⟩ := Kc.elim_finite_subcover O Oopen covers
  obtain ⟨x,X,hx⟩ := finite t
  have Y := T X
  obtain ⟨i, Y⟩ := mem_iUnion.mp Y
  obtain ⟨I,I'⟩ := mem_iUnion.mp Y
  exact I' (hx i I)

theorem actualNH_density_normalization_unique_in_same_linear_solution_space
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : Submodule ℝ X) (m : S→ₗ[ℝ]ℝ)
    (nonzero : ∀ v : S,v≠0→m v≠0) (u : S) (U : m u≠0) :
    ∃! v : S,m v=1 := by
  refine ⟨(m u)⁻¹ • u,?_,?_⟩
  · change m ((m u)⁻¹ • u)=1
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ U]
  · intro v V
    change m v=1 at V
    apply sub_eq_zero.mp
    by_contra e
    have H := nonzero (v-(m u)⁻¹ • u) e
    rw [map_sub,map_smul,smul_eq_mul,inv_mul_cancel₀ U,V,sub_self] at H
    exact H rfl

theorem actualNH_density_same_normalization_forces_actual_symmetry
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : Submodule ℝ X) (m : S→ₗ[ℝ]ℝ)
    (φ : S→S) (preserves : ∀ v,m (φ v)=m v)
    (u : S) (U : m u=1) (uniq : ∃! v : S,m v=1) :
    φ u=u := by
  obtain ⟨v,V,h⟩ := uniq
  exact (h _ ((preserves u).trans U)).trans (h _ U).symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNH_same_compact_density_candidates_have_common_weak_solution
#print axioms EMClassification.Tod4.actualNH_density_normalization_unique_in_same_linear_solution_space
#print axioms EMClassification.Tod4.actualNH_density_same_normalization_forces_actual_symmetry
