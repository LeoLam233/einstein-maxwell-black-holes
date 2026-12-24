import C30RSeatSpin.OriginalPhysicalClosedExcisionPreservesEveryActualPositiveDegreeRelativeClass

/-! A finite genuine singular chain is supported in the compact union
of its own simplex images. Local orientation comparisons therefore
hold on actual neighborhoods of a closed physical support whenever
their genuine boundary data are disjoint from it: no Lebesgue
representative or fixed triangulation of the cut is required. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Metric
open scoped Topology
noncomputable section
set_option autoImplicit false

universe u
variable {X : Type u} [TopologicalSpace X]

def originalFinitePhysicalSingularSupport {n : ℕ} (z : NativeChain X n) : Set X :=
  ⋃ p : z.support, Set.range (p.val : C(NativeSimplex n,X))

theorem the_true_finite_singular_support_is_compact {n : ℕ} (z : NativeChain X n) :
    IsCompact (originalFinitePhysicalSingularSupport z) := by
  classical
  exact isCompact_iUnion (fun p : z.support=>isCompact_range p.val.continuous)

theorem the_true_finite_singular_support_is_the_exact_reader_of_its_original_subspace
    {n : ℕ} (z : NativeChain X n) (B : Set X) :
    z∈originalChainIn B n ↔ originalFinitePhysicalSingularSupport z⊆B := by
  rw [original_support_in_actual_subspace_iff]
  constructor
  · intro h x hx
    obtain ⟨p,hp⟩:=mem_iUnion.mp hx
    exact h p.val p.property hp
  · intro h p hp x hx
    exact h (mem_iUnion.mpr ⟨⟨p,hp⟩,hx⟩)

theorem one_actual_chain_avoiding_an_original_support_already_avoids_a_true_open_neighborhood_of_that_support
    [T2Space X] {n : ℕ} (z : NativeChain X n) (A : Set X) (h : z∈originalChainIn Aᶜ n) :
    ∃ U : Set X,IsOpen U ∧ A⊆U ∧ z∈originalChainIn Uᶜ n := by
  let U := (originalFinitePhysicalSingularSupport z)ᶜ
  have hc : IsClosed (originalFinitePhysicalSingularSupport z) := (the_true_finite_singular_support_is_compact z).isClosed
  have h' := (the_true_finite_singular_support_is_the_exact_reader_of_its_original_subspace z Aᶜ).1 h
  refine ⟨U,hc.isOpen_compl,?_,?_⟩
  · intro x ax sx
    exact h' sx ax
  · apply (the_true_finite_singular_support_is_the_exact_reader_of_its_original_subspace z Uᶜ).2
    change originalFinitePhysicalSingularSupport z⊆(originalFinitePhysicalSingularSupport z)ᶜᶜ
    rw [compl_compl]

theorem one_actual_relative_class_that_bounds_off_an_original_support_already_bounds_off_one_true_open_neighborhood
    [T2Space X] (A : Set X) (n : ℕ) (z : NativeChain X (n+1))
    (hz : originalActualRelativeDegreeCycle Aᶜ n z) (zero : originalActualRelativeDegreeNull Aᶜ n z) :
    ∃ U : Set X,IsOpen U ∧ A⊆U ∧
      originalActualRelativeDegreeCycle Uᶜ n z ∧ originalActualRelativeDegreeNull Uᶜ n z := by
  obtain ⟨w,hw⟩:=zero
  obtain ⟨T,To,AT,sub⟩:=one_actual_chain_avoiding_an_original_support_already_avoids_a_true_open_neighborhood_of_that_support _ A hw
  obtain ⟨V,Vo,AV,br⟩:=one_actual_chain_avoiding_an_original_support_already_avoids_a_true_open_neighborhood_of_that_support _ A hz
  refine ⟨T∩V,To.inter Vo,fun _ x=>⟨AT x,AV x⟩,?_,⟨w,?_⟩⟩
  · exact original_chain_inside_mono (Set.compl_subset_compl.mpr Set.inter_subset_right) br
  · exact original_chain_inside_mono (Set.compl_subset_compl.mpr Set.inter_subset_left) sub

#print axioms one_actual_chain_avoiding_an_original_support_already_avoids_a_true_open_neighborhood_of_that_support
#print axioms one_actual_relative_class_that_bounds_off_an_original_support_already_bounds_off_one_true_open_neighborhood
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
