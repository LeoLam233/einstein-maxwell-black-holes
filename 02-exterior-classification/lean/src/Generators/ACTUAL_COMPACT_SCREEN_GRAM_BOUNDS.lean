import TOD6_HORIZON_GENERATOR_ACTUAL_COMPACT_COMMON_LAUNCH_RADIUS_R2

open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {P E F : Type*} [TopologicalSpace P] [CompactSpace P]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- A genuine compact frame's screen Gram form stays uniformly
positive on a smaller shared tubular slab; the positivity is on
all unit screen vectors before the frame and radius are chosen. -/
theorem horizon_generator_actual_compact_screen_gram_bounds
    (q : E × (P × F) → ℝ) (hQ : Continuous q)
    (a : ℝ) (ha : 0 < a)
    (h₀ : ∀ p : P, ∀ v : F, ‖v‖ = 1 → a ≤ q (0,(p,v))) :
    ∃ ε > (0:ℝ), ∀ r : E, ‖r‖ < ε → ∀ p : P, ∀ v : F, ‖v‖ = 1 →
      a/2 ≤ q (r,(p,v)) := by
  have hC : IsCompact (sphere (0:F) 1) := isCompact_sphere 0 1
  let _ : CompactSpace (sphere (0:F) 1) := isCompact_iff_compactSpace.mp hC
  let Q : E × (P × sphere (0:F) 1) → ℝ :=
    fun y => q (y.1,(y.2.1,y.2.2.val))
  have hQc : Continuous Q := hQ.comp
    (continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_subtype_val.comp continuous_snd.snd)))
  let U := {y | a/2 < Q y}
  have hU : IsOpen U := isOpen_lt continuous_const hQc
  have h0 (z : P × sphere (0:F) 1) : ((0:E),z) ∈ U := by
    have hv : ‖z.2.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using z.2.property
    exact (half_lt_self ha).trans_le (h₀ z.1 z.2.val hv)
  obtain ⟨ε,hε,hAll⟩ := horizon_generator_compact_frame_common_open_radius U hU h0
  refine ⟨ε,hε,?_⟩
  intro r hr p v hv
  let u : sphere (0:F) 1 := ⟨v,by simpa only [mem_sphere,dist_zero_right] using hv⟩
  have h : a/2 < Q (r,(p,u)) := hAll r hr (p,u)
  exact h.le

end
end EMClassification
#print axioms EMClassification.horizon_generator_actual_compact_screen_gram_bounds
