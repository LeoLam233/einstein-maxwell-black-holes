import TOD6_OTHER_END_ACTUAL_SIDE_GERM_TRANSFERS_NEARBY_CLOSURE
open Set Filter
open scoped Topology
namespace EMClassification

/-- Equality of the original separated labels is precisely what
transfers local signed tests after restriction to the actual cut. -/
theorem other_end_actual_same_label_reads_equivalent_signed_tests
    {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
    (j : E → M) (x : E) (A B : Set M) (F G : E → Prop)
    (hCont : ContinuousAt j x) (hLabel : 𝓝[A] (j x) = 𝓝[B] (j x))
    (hA : ∀ᶠ y in 𝓝 x, j y ∈ A ↔ F y)
    (hB : ∀ᶠ y in 𝓝 x, j y ∈ B ↔ G y) :
    ∀ᶠ y in 𝓝 x, F y ↔ G y := by
  have hAB := nhdsWithin_eq_iff_eventuallyEqSet.mp hLabel
  filter_upwards [hA,hB,hCont.tendsto.eventually hAB] with y ha hb hab
  exact ha.symm.trans ((Iff.of_eq hab).trans hb)

end EMClassification
#print axioms EMClassification.other_end_actual_same_label_reads_equivalent_signed_tests
