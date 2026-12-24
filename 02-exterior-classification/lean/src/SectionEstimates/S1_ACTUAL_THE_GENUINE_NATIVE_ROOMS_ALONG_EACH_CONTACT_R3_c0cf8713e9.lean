import TOD4_TOD5_S1_ACTUAL_ONE_RAW_SELECTED_LABEL_PAYS_ITS_STRUCTURED_LARGE_NATIVE_CATALOGUE_ENTRY_WITH_THE_TRUE_FUTURE_COLUMN

namespace EMClassification.Tod4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
noncomputable section

/-- A large exact native clock is truly continuous wherever its
own physical product reaches. In particular the original compact
old clocks are continuous on the old labels, as needed when
shrinking all their closed overlap buffers simultaneously. -/
theorem actualS1_the_catalogue_clock_is_continuous_on_all_the_same_retained_old_labels
    {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (D K : Set X) (τ : X→ℝ) (F : ι→ActualS1LargeExactClockRectangle (Y:=Y) D τ)
    (covers : ∀ x∈K,∃ i : ι,x∈(F i).F.target) :
    Continuous (τ∘(Subtype.val : K→X)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨i,X⟩ := covers x.val x.property
  let e := (F i).F
  have eq : τ =ᶠ[𝓝 x.val] (fun y=>(e.symm y).1) := by
    filter_upwards [e.open_target.eventually_mem X] with y Y
    have c := (F i).clk (e.symm y) (e.map_target Y)
    rwa [e.right_inv Y] at c
  have c : ContinuousAt (fun y=>(e.symm y).1) x.val :=
    continuous_fst.continuousAt.comp
      (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds X))
  exact (c.congr eq.symm).comp continuous_subtype_val.continuousAt

variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- At every true source point of a catalogue product, in particular
its physical weak contact, the original chart has an actual local
inverse. This is data for the second temporal clock on the same
copied closed weak graph. -/
theorem actualS1_each_genuine_native_catalogue_contact_owns_a_true_inverse_for_the_original_projection
    (H : ClassificationInput (M:=M) (S:=S)) (π : X→M) (τ : X→ℝ)
    (V : (y : M)→TVec y) (D : Set X) (x : X)
    (C : ActualS1TrueFirstCatalogueEntry H π τ V D x)
    (z : ℝ×SpaceModel) (Z : z∈C.box.F.source) :
    ∃ e : OpenPartialHomeomorph X M,C.box.F z∈e.source∧EqOn π e e.source := by
  let N := C.N
  have ode := (C.reads z Z).2.2.2.1
  have n : C.box.F z∈N.U := ode.1
  exact ⟨N.A,N.inA n,N.physical⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_the_catalogue_clock_is_continuous_on_all_the_same_retained_old_labels
#print axioms EMClassification.Tod4.actualS1_each_genuine_native_catalogue_contact_owns_a_true_inverse_for_the_original_projection
