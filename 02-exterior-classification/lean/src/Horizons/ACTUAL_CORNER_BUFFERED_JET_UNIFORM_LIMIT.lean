import TOD2_WEDGE_ACTUAL_FIRST_JET_EXTEND_PRICE_R3

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A convergent original interior jet sequence identifies a
uniform one-sided jet limit by the same buffered Lipschitz bound.
No differentiability at the edge is needed to read this limit. -/
theorem horizon_corner_buffered_actual_jet_uniform_limit
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (S : Set X) (K : NNReal) (hLip : LipschitzOnWith K f S)
    (x₀ : X) (j : Y) (s : ℕ → X) (hs : ∀ n, s n ∈ S)
    (hx : Tendsto s atTop (𝓝 x₀)) (hj : Tendsto (f ∘ s) atTop (𝓝 j)) :
    Tendsto f (𝓝[S] x₀) (𝓝 j) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  let δ := r/(4*((K:ℝ)+1))
  have hδ : 0 < δ := div_pos hr (by positivity)
  have hKd : (K:ℝ)*(2*δ) ≤ r/2 := by
    have hEq : 4*((K:ℝ)+1)*δ = r := by
      dsimp only [δ]
      rw [mul_div_cancel₀ _ (show 4*((K:ℝ)+1) ≠ 0 by positivity)]
    nlinarith only [hEq,hδ.le]
  have hx' := hx.eventually (ball_mem_nhds x₀ hδ)
  have hj' := hj.eventually (ball_mem_nhds j (half_pos hr))
  obtain ⟨n,hn,hjn⟩ := (hx'.and hj').exists
  have hNear : ∀ᶠ x in 𝓝[S] x₀, x ∈ S ∧ dist x x₀ < δ :=
    (show ∀ᶠ x in 𝓝[S] x₀, x ∈ S from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x₀ hδ))
  filter_upwards [hNear] with x h
  have hD := hLip.dist_le_mul x h.1 (s n) (hs n)
  have hS : dist (s n) x₀ < δ := hn
  have hT : dist x (s n) ≤ 2*δ := by
    have ht := dist_triangle x x₀ (s n)
    rw [dist_comm x₀ (s n)] at ht
    linarith only [ht,h.2,hS]
  have hR := hD.trans ((mul_le_mul_of_nonneg_left hT K.property).trans hKd)
  have hJ : dist (f (s n)) j < r/2 := hjn
  have hLast := dist_triangle (f x) (f (s n)) j
  linarith only [hLast,hR,hJ]

end
end EMClassification
#print axioms EMClassification.horizon_corner_buffered_actual_jet_uniform_limit
