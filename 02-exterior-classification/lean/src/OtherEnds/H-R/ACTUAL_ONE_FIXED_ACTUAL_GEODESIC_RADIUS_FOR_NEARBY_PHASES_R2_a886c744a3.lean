import TOD6_HORIZON_GENERATOR_ACTUAL_REAL_NORMAL_RADIAL_ARC_R2

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Uniformity in both base point and the physical launch vector, inside
one genuine chart-IVP domain. The centre need not be the launch of
the eventual neighbouring ray. -/
theorem other_end_actual_one_chart_initial_value_domain_has_uniform_radial_room_around_a_moving_phase
    (V : Set GeodesicState) (hV : IsOpen V) (x v : SpaceTimeModel) (hx : (x,0)∈V) :
    ∃ U : Set GeodesicState, IsOpen U ∧ (x,v)∈U ∧ ∃ ε>(0:ℝ),
      ∀ q∈U, ∀ r∈Icc (-ε) ε, (q.1,r • q.2)∈V := by
  let f : GeodesicState × ℝ→GeodesicState := fun z => (z.1.1,z.2 • z.1.2)
  have hF : Continuous f := by dsimp [f]; fun_prop
  have hO : IsOpen (f ⁻¹' V) := hV.preimage hF
  have h0 : ((x,v),(0:ℝ))∈f ⁻¹' V := by simpa [f] using hx
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds h0)
  refine ⟨Metric.ball (x,v) (δ/2),Metric.isOpen_ball,Metric.mem_ball_self (half_pos hδ),δ/2,half_pos hδ,?_⟩
  intro q hq r hr
  have hq' := Metric.mem_ball.mp hq
  have hr' : |r|≤δ/2 := abs_le.mpr hr
  change (q,r)∈f ⁻¹' V
  apply hB
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
  exact ⟨hq'.trans (half_lt_self hδ),hr'.trans_lt (half_lt_self hδ)⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_one_chart_initial_value_domain_has_uniform_radial_room_around_a_moving_phase
