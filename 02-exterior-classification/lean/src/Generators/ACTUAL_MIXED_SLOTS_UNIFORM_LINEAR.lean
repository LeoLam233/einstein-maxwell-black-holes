import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_RADIAL_FIRST_ORDER_PRICE_R3

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {P : Type*} [TopologicalSpace P]

/-- The mixed longitudinal screen slots have no constant term
on the actual central sheet. Their original radial first-jet
bound therefore pays the uniform O(r) error. -/
theorem horizon_generator_actual_mixed_slots_uniform_linear
    (K : Set P) (hK : IsCompact K) (R : ℝ) (hR : 0 ≤ R)
    (m D : P × ℝ → ℝ) (hM : ContinuousOn m (K ×ˢ Icc 0 R))
    (hD : ContinuousOn D (K ×ˢ Icc 0 R))
    (hDer : ∀ p ∈ K, ∀ r ∈ Ioo (0:ℝ) R, HasDerivAt (fun s => m (p,s)) (D (p,r)) r)
    (hZero : ∀ p ∈ K, m (p,0) = 0) :
    ∃ C ≥ 0, ∀ p ∈ K, ∀ r ∈ Icc (0:ℝ) R, |m (p,r)| ≤ C*r := by
  obtain ⟨C,hC,h⟩ := horizon_generator_compact_radial_first_order_price K hK R hR m D hM hD hDer
  exact ⟨C,hC,fun p hp r hr => by simpa only [hZero p hp,sub_zero] using h p hp r hr⟩

end
end EMClassification
#print axioms EMClassification.horizon_generator_actual_mixed_slots_uniform_linear
