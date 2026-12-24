import TOD6_HORIZON_GENERATOR_FINITE_LIFT_TAIL_LENGTH_LIMIT

open Set Filter Metric
open scoped Topology
namespace EMClassification

/-- A bounded positive local lift cannot end at either upper wall.
In the original (s,b,r) chart any finite limiting point is on r=0,
or is a point of the *interior* positive tube. -/
theorem horizon_generator_finite_lift_tail_terminal_alternative
    {B M X : Type*} [NormedAddCommGroup B] [CompleteSpace B]
    [TopologicalSpace M] [T2Space M]
    {l : Filter X} [l.NeBot]
    (ψ : X → ℝ × (B × ℝ)) (L : X → ℝ) (L₀ : ℝ)
    (hL : Tendsto L l (𝓝 L₀)) (C : ℝ) (hC : 0 ≤ C)
    (J : Set X) (hJ : J ∈ l)
    (hBound : ∀ s ∈ J, ∀ t ∈ J, dist (ψ s) (ψ t) ≤ C * |L s - L t|)
    (ϕ : ℝ × (B × ℝ) → M) (hϕ : Continuous ϕ) (y : M)
    (hy : Tendsto (ϕ ∘ ψ) l (𝓝 y))
    (rb rr : ℝ) (hb : 0 < rb) (hr : 0 < rr)
    (hScreen : ∀ᶠ s in l, ‖(ψ s).2.1‖ ≤ rb/2)
    (hRadius : ∀ᶠ s in l, (ψ s).2.2 ∈ Icc 0 (rr/2)) :
    ∃ q : ℝ × (B × ℝ), Tendsto ψ l (𝓝 q) ∧
      ϕ q = y ∧ ‖q.2.1‖ < rb ∧ (q.2.2 = 0 ∨ q.2.2 ∈ Ioo 0 rr) := by
  obtain ⟨q,hq⟩ := horizon_generator_lift_limit_from_tail_length ψ L L₀ hL C hC J hJ hBound
  have he : ϕ q = y := tendsto_nhds_unique (hϕ.continuousAt.tendsto.comp hq) hy
  have hB : Tendsto (fun t => ‖(ψ t).2.1‖) l (𝓝 ‖q.2.1‖) :=
    (continuous_norm.comp (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp hq
  have hR : Tendsto (fun t => (ψ t).2.2) l (𝓝 q.2.2) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hq
  have hB' := isClosed_Iic.mem_of_tendsto hB hScreen
  have hR' := isClosed_Icc.mem_of_tendsto hR hRadius
  refine ⟨q,hq,he,hB'.trans_lt (by linarith),?_⟩
  by_cases hzero : q.2.2 = 0
  · exact Or.inl hzero
  · exact Or.inr ⟨lt_of_le_of_ne hR'.1 (Ne.symm hzero),hR'.2.trans_lt (by linarith)⟩
end EMClassification
#print axioms EMClassification.horizon_generator_finite_lift_tail_terminal_alternative