import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_TWO_GAP_LOCAL_CHART_R2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {Y : Type*}

/-- After extension along a genuine physical side, the sign of the
extended gap describes exactly that side, using the original lip
as the zero section and the positive vertical derivative. -/
theorem original_corner_extended_gap_same_lip_exact_sign
    (g : Y × ℝ → ℝ) (a : Y → ℝ) (y : Y) (l r : ℝ)
    (ha : a y ∈ Ioo l r)
    (h0 : g (y,a y) = 0)
    (hc : ContinuousOn (fun t => g (y,t)) (Icc l r))
    (hDer : ∀ t ∈ Ioo l r, ∃ D > (0:ℝ), HasDerivAt (fun t => g (y,t)) D t) :
    ∀ t ∈ Ioo l r, (0 < g (y,t) ↔ a y < t) ∧ (g (y,t) = 0 ↔ t = a y) := by
  let f := fun t => g (y,t)
  have hD (t : ℝ) (ht : t ∈ Ioo l r) : 0 < deriv f t := by
    obtain ⟨D,hD,hf⟩ := hDer t ht
    rw [hf.deriv]
    exact hD
  have hMono : StrictMonoOn f (Icc l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc l r) hc
    intro x hx
    rw [interior_Icc] at hx
    exact hD x hx
  have ha' := Ioo_subset_Icc_self ha
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have hz : f (a y) = 0 := h0
  refine ⟨?_,?_⟩
  · rw [←hz]
    constructor
    · intro h
      by_contra! hn
      exact (not_lt_of_ge (hMono.monotoneOn ht' ha' hn)) h
    · exact fun h => hMono ha' ht' h
  · rw [←hz]
    exact ⟨fun h => hMono.injOn ht' ha' h,fun h => congrArg f h⟩

end
end EMClassification
#print axioms EMClassification.original_corner_extended_gap_same_lip_exact_sign
