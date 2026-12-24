import TOD6_GRAPH_LABEL_COUNTABLE_SUM_R3
import TOD6_SET_INTEGRAL_LOCALIZE

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- Local signed convergence across the actual sphere-label atlas:
the companion sum is exactly the absolute integral, so the finite
spacetime partition can later be interchanged without cancellation. -/
theorem nullArea_graphLabel_sums_whole {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {A : Set X} (hA : MeasurableSet A) (C : ℕ → Set X)
    (hC : ∀ n, MeasurableSet (C n)) (hd : Pairwise (Disjoint on C))
    (hCA : ∀ n, C n ⊆ A) (hNull : μ (A \ ⋃ n, C n) = 0)
    (w : X → ℝ) (hI : Integrable w μ) (hS : support w ⊆ A)
    (u v : ℕ → ℝ) (hU : ∀ n, u n = ∫ x in C n, w x ∂μ)
    (hV : ∀ n, v n = ∫ x in C n, |w x| ∂μ) :
    HasSum u (∫ x, w x ∂μ) ∧ HasSum v (∫ x, |w x| ∂μ) := by
  have hs : support (fun x => |w x|) ⊆ A := fun x hx => hS (fun h => hx (by change |w x| = 0; rw [h,abs_zero]))
  have hu := nullArea_graphLabel_countable_sum μ A C hC hd hCA hNull w hI.integrableOn u hU
  have hv := nullArea_graphLabel_countable_sum μ A C hC hd hCA hNull
    (fun x => |w x|) hI.abs.integrableOn v hV
  have hAll (f : X → ℝ) (hf : support f ⊆ A) : (∫ x in A, f x ∂μ) = ∫ x, f x ∂μ := by
    simpa only [setIntegral_univ] using
      nullArea_setIntegral_support_congr μ hA MeasurableSet.univ f hf
        (fun x hx => ⟨fun _ => mem_univ _,fun _ => hx⟩)
  rw [hAll w hS] at hu
  rw [hAll (fun x => |w x|) hs] at hv
  exact ⟨hu,hv⟩

end
end EMClassification
#print axioms EMClassification.nullArea_graphLabel_sums_whole
