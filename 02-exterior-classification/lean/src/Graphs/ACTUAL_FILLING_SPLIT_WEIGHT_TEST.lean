import TOD4_GRAPH_ACTUAL_PHYSICAL_CHART_TEST_PAIRING_R4

/-! Exact chart probe for one weighted gradient slot. Division is
only on the true nonvanishing patch, and the same probe is zero off
the original test support, including the boundary of the chart. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

variable {Y : Type*} [TopologicalSpace Y]

def actualFillingSplitWeightTest (W : Set Y) (w p : Y→ℝ) : Y→ℝ := by
  classical
  exact W.piecewise (fun x=>p x/w x) (fun _=>0)

theorem actualFilling_test_divides_local_nonvanishing_weight
    (W : Set Y) (WO : IsOpen W) (w p : Y→ℝ) (wC : ContinuousOn w W)
    (wZ : ∀ x∈W,w x≠0) (pC : Continuous p) (pS : tsupport p⊆W) :
    let q := actualFillingSplitWeightTest W w p
    Continuous q ∧ tsupport q⊆tsupport p ∧ (∀ x,q x*w x=p x) := by
  intro q
  classical
  have read (x : Y) (hx : x∈W) : q x=p x/w x :=
    piecewise_eq_of_mem _ _ _ hx
  have off (x : Y) (hx : x∉tsupport p) : q x=0 := by
    have z : p x=0 := image_eq_zero_of_notMem_tsupport hx
    by_cases h : x∈W
    · rw [read x h,z,zero_div]
    · exact piecewise_eq_of_notMem _ _ _ h
  have U : tsupport q⊆tsupport p := by
    apply closure_minimal _ (isClosed_tsupport p)
    intro x h
    by_contra! f
    exact h (off x f)
  refine ⟨continuous_iff_continuousAt.mpr ?_,U,?_⟩
  · intro x
    by_cases h : x∈W
    · have C := (pC.continuousOn.div wC wZ).congr (fun y hy=>read y hy)
      exact C.continuousAt (WO.mem_nhds h)
    · have v : x∈(tsupport p)ᶜ := fun f=>h (pS f)
      exact continuousAt_const.congr_of_eventuallyEq
        ((isClosed_tsupport p).isOpen_compl.eventually_mem v |>.mono off)
  · intro x
    by_cases h : x∈W
    · rw [read x h,div_mul_cancel₀ _ (wZ x h)]
    · have Z : x∉tsupport p := fun hx=>h (pS hx)
      rw [off x Z,zero_mul,image_eq_zero_of_notMem_tsupport Z]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_test_divides_local_nonvanishing_weight
