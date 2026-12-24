import TOD4_TOD5_S1_ACTUAL_THE_TRUE_COMPACT_TRANSVERSE_BASE_PAYS_A_FINITE_SMOOTH_SUBORDINATE_PARTITION_ON_AN_OPEN_BUFFER_R3
namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section
variable {Q : Type*} [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
  [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q]

set_option maxHeartbeats 6300000 in
/-- On the actual smooth transverse base, a compact inner region
and an open support region can be separated by one cutoff. It
is literally one near the inner chart germs and literally zero
near the retained outer chart germs. In the intervening open
region only the already strict original annulus is used. -/
theorem actualS1_the_same_native_base_has_a_smooth_cutoff_with_constant_germs_on_the_inner_core_and_the_unchanged_outside
    (K U : Set Q) (KC : IsCompact K) (UO : IsOpen U) (KU : K⊆U) :
    ∃ χ : Q→ℝ,ContMDiff CutModel RModel ∞ χ ∧ tsupport χ⊆U ∧
      (∀ x,χ x∈Icc (0:ℝ) 1)∧
      (∀ x∈K,χ=ᶠ[𝓝 x](fun _=>1))∧
      (∀ x∉U,χ=ᶠ[𝓝 x](fun _=>0))∧
      ∀ (e : OpenPartialHomeomorph Q SpaceModel) (z : SpaceModel),z∈e.target→
        ((e.symm z∈K→χ∘e.symm=ᶠ[𝓝 z](fun _=>1))∧
         (e.symm z∉U→χ∘e.symm=ᶠ[𝓝 z](fun _=>0))) := by
  let _ : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace SpaceModel Q
  obtain ⟨A,AC,_,intA,AU⟩ := exists_compact_closed_between KC UO KU
  obtain ⟨b,one,zero,range⟩ := exists_contMDiffMap_one_nhds_of_subset_interior CutModel
    (n:=(⊤ : ENat)) KC.isClosed intA
  let χ : Q→ℝ := b
  have φ : tsupport χ⊆U := by
    have t : support χ⊆A := by
      intro z Z
      by_contra N
      exact Z (zero z N)
    exact (closure_minimal t AC.isClosed).trans AU
  have one' : ∀ x∈K,χ=ᶠ[𝓝 x](fun _=>1) := by
    intro x X
    have h : 𝓝 x≤𝓝ˢ K := nhds_le_nhdsSet X
    exact one.filter_mono h
  have zero' : ∀ x∉U,χ=ᶠ[𝓝 x](fun _=>0) := by
    intro x X
    have Y : x∉tsupport χ := fun h=>X (φ h)
    filter_upwards [isClosed_closure.isOpen_compl.eventually_mem Y] with y Y'
    exact notMem_support.mp (fun A=>(show y∉tsupport χ from Y') (subset_closure A))
  refine ⟨χ,b.contMDiff,φ,range,one',zero',?_⟩
  intro e z Z
  have E := (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds Z)).tendsto
  exact ⟨fun y=>E.eventually (one' _ y),fun y=>E.eventually (zero' _ y)⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_same_native_base_has_a_smooth_cutoff_with_constant_germs_on_the_inner_core_and_the_unchanged_outside
