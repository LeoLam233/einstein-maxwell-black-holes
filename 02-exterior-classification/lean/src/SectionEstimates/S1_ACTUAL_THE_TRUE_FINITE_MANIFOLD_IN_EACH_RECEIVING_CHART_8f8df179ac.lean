import TOD4_TOD5_S1_ACTUAL_THE_SAME_RAW_WEAK_SECTION_GETS_A_FINITE_SMOOTH_PARTITION_IN_ITS_OWN_WORKING_ATLAS_R3
import TOD4_TOD5_S1_ACTUAL_THE_FINITE_NATIVE_BLEND_IS_STRICT_ON_ITS_OWN_PHYSICAL_ARRIVAL_CONE_NOT_JUST_ON_ITS_LOCAL_APPROXIMANTS

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology ContDiff BigOperators
noncomputable section

/-- In a real receiving chart, the pullback of an inactive
manifold partition weight vanishes on an actual open germ.
Closed active support is read in that same buffer; values
of the total inverse outside the chart target play no role. -/
theorem actualS1_the_true_chart_inverse_preserves_active_closed_partition_support_inside_its_target
    {Y : Type*} [TopologicalSpace Y] (e : OpenPartialHomeomorph Y SpaceModel)
    (χ : Y→ℝ) (x : SpaceModel) (X : x∈e.target) :
    x∈tsupport (χ∘e.symm)→e.symm x∈tsupport χ := by
  intro A
  by_contra B
  have eC := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds X)
  have N : e.symm ⁻¹' (tsupport χ)ᶜ∈𝓝 x := eC.tendsto
    ((isClosed_tsupport χ).isOpen_compl.mem_nhds B)
  obtain ⟨y,Y,S⟩ := mem_closure_iff_nhds.mp A _ N
  exact Y (subset_closure (show e.symm y∈support χ from S))

/-- The same manifold partition has exact mass on a
neighborhood in each native chart, and its active
pulled-back pieces are exactly subject to their old
subordination. This is the input of the true moved-cone
finite derivative calculation, with no global chart cutoffs. -/
theorem actualS1_the_same_native_chart_reads_the_real_partition_mass_germ_and_each_active_support
    {Y I : Type*} [TopologicalSpace Y] (e : OpenPartialHomeomorph Y SpaceModel)
    (χ : I→Y→ℝ) (J : Finset I) (N : Set Y) (NO : IsOpen N)
    (mass : ∀ z∈N,∑ i∈J,χ i z=1)
    (pos : ∀ z∈N,∀ i∈J,0≤χ i z)
    (O : I→Set Y) (supp : ∀ i∈J,tsupport (χ i)⊆O i)
    (x : SpaceModel) (X : x∈e.target) (XN : e.symm x∈N) :
    let φ := fun i=>χ i∘e.symm
    ((fun y=>∑ i∈J,φ i y)=ᶠ[𝓝 x](fun _=>(1:ℝ)))∧
    (∀ i∈J,0≤φ i x)∧
    ∀ i∈J,x∈tsupport (φ i)→e.symm x∈O i := by
  intro φ
  have eC := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds X)
  refine ⟨?_,pos _ XN,?_⟩
  · filter_upwards [eC.tendsto.eventually (NO.eventually_mem XN)] with y Y
    exact mass _ Y
  · intro i I A
    exact supp i I (actualS1_the_true_chart_inverse_preserves_active_closed_partition_support_inside_its_target e (χ i) x X A)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_true_chart_inverse_preserves_active_closed_partition_support_inside_its_target
#print axioms EMClassification.Tod4.actualS1_the_same_native_chart_reads_the_real_partition_mass_germ_and_each_active_support
