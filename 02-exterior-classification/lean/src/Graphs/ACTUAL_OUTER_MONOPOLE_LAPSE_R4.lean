import TOD4_GRAPH_ACTUAL_OUTER_ERNST_NORMALIZED_LAPSE_R4

/-! Exact handoff from the original harmonic monopoles to the
distinguished actual lapse. The potential used here is literally
U=(1-E)/2 and the same Φ on the same outward ray. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology
noncomputable section

theorem actualGraph_outer_same_far_quotient
    (U Φ : ℝ→ℂ) (β : ℂ)
    (u : Tendsto (fun r : ℝ=>(r:ℂ)*U r) atTop (𝓝 1))
    (p : Tendsto (fun r : ℝ=>(r:ℂ)*Φ r) atTop (𝓝 β)) :
    Tendsto (fun r=>Φ r/U r) atTop (𝓝 β) ∧
      ∀ᶠ r in atTop,‖Φ r/U r‖≤‖β‖+1 := by
  have Z : Tendsto (fun r : ℝ=>((r:ℂ)*Φ r)/((r:ℂ)*U r)) atTop (𝓝 β) := by
    change Tendsto ((fun r : ℝ=>(r:ℂ)*Φ r)/(fun r : ℝ=>(r:ℂ)*U r)) atTop (𝓝 β)
    simpa only [div_one] using p.div u one_ne_zero
  have Q : Tendsto (fun r=>Φ r/U r) atTop (𝓝 β) := by
    apply Z.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r r₁
    have T : (r:ℂ)≠0 := by exact_mod_cast (zero_lt_one.trans_le r₁).ne'
    exact mul_div_mul_left _ _ T
  refine ⟨Q,?_⟩
  filter_upwards [Q.norm (Iio_mem_nhds (lt_add_of_pos_right ‖β‖ zero_lt_one))] with r h
  exact h.le

theorem actualGraph_outer_Ernst_mass_monopole_controls_same_lapse
    (Epot Φ : ℝ→ℂ) (β : ℂ) (P b Λ m N : ℝ→ℝ)
    (e : Tendsto (fun r : ℝ=>(r:ℂ)*(Epot r-1)) atTop (𝓝 (-2)))
    (p : Tendsto (fun r : ℝ=>(r:ℂ)*Φ r) atTop (𝓝 β)) :
    let U := fun r=>(1-Epot r)/2
    (∀ᶠ r in atTop,P r=(1/U r-1).re ∧ b r= -(1/U r-1).im ∧
      0≤Λ r ∧ (Λ r)^2=(P r)^2+(b r)^2+‖Φ r/U r‖^2-1 ∧
      m r=P r+1-‖Φ r/U r‖^2/2 ∧ Λ r≤N r ∧ N r≤m r) →
    Tendsto (fun r=>N r/r) atTop (𝓝 1) := by
  intro U read
  have U' : Tendsto (fun r : ℝ=>(r:ℂ)*U r) atTop (𝓝 1) := by
    have L : Tendsto (fun r : ℝ=>((r:ℂ)*(Epot r-1))/(-2)) atTop (𝓝 1) := by
      convert e.div_const (-2) using 1
      norm_num
    apply L.congr'
    exact Eventually.of_forall (fun r=>by dsimp [U]; ring)
  obtain ⟨_,bnd⟩ := actualGraph_outer_same_far_quotient U Φ β U' p
  exact actualGraph_outer_Ernst_normalized_controls_actual_lapse U Φ P b Λ m N U' (‖β‖+1) bnd read

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_outer_same_far_quotient
#print axioms EMClassification.Tod4.actualGraph_outer_Ernst_mass_monopole_controls_same_lapse
