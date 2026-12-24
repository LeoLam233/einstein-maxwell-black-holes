import TOD6_HORIZON_FINITE_FAMILY_COMPACT_BOUND

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A cofinal path can move between finitely many buffered physical
charts. Eventually every eligible chart contains the terminal point
in its buffer, so one may bound all inverse transitions at its germs. -/
theorem horizon_finite_closed_chart_buffers_only_terminal
    {ι X E : Type*} [Finite ι] [TopologicalSpace X]
    {l : Filter E} {q : E → X} {x : X} (hq : Tendsto q l (𝓝 x))
    (K : ι → Set X) (hK : ∀ i, IsClosed (K i)) :
    ∀ᶠ t in l, ∀ i, q t ∈ K i → x ∈ K i := by
  classical
  have hOne (i : ι) : ∀ᶠ t in l, q t ∈ K i → x ∈ K i := by
    by_cases hx : x ∈ K i
    · exact Filter.Eventually.of_forall (fun _ _ => hx)
    · filter_upwards [hq.eventually ((hK i).isOpen_compl.eventually_mem hx)] with t ht hin
      exact (ht hin).elim
  exact Filter.eventually_all.mpr hOne

end
end EMClassification
#print axioms EMClassification.horizon_finite_closed_chart_buffers_only_terminal