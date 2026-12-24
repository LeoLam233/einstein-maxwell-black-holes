import TOD4_GRAPH_ACTUAL_OUTER_SIGNED_TRUNCATION_TRUE_GRADIENT_R3

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

def actualOuterHeightZeroFilled (B R₀ : ℝ) (u : SpaceModel→ℝ) : SpaceModel→ℝ :=
  fun x=>if ‖x‖≤R₀ then 0 else actualOuterSignedHeightTruncation B u x

theorem actualOuterHeight_same_truncation_vanishes_below_threshold
    (B : ℝ) (u : SpaceModel→ℝ) (x : SpaceModel) (Q : |u x|≤B) :
    actualOuterSignedHeightTruncation B u x=0 := by
  obtain ⟨A,D⟩ := abs_le.mp Q
  have N : -u x-B≤0 := by linarith only [A]
  simp only [actualOuterSignedHeightTruncation,max_eq_right (sub_nonpos.mpr D),
    max_eq_right N,sub_self]

theorem actualOuterHeight_same_zero_filled_truncation_continuous
    (B R₀ : ℝ) (u : SpaceModel→ℝ)
    (C : ∀ x,R₀≤‖x‖→ContinuousAt u x) (S : ∀ x,‖x‖=R₀→|u x|≤B) :
    Continuous (actualOuterHeightZeroFilled B R₀ u) := by
  rw [continuous_iff_continuousAt]
  intro x
  let g := actualOuterSignedHeightTruncation B u
  let w := actualOuterHeightZeroFilled B R₀ u
  have base (H : R₀≤‖x‖) : ContinuousAt g x :=
    (((C x H).sub continuousAt_const).max continuousAt_const).sub
      ((((C x H).neg).sub continuousAt_const).max continuousAt_const)
  rcases lt_trichotomy ‖x‖ R₀ with A|A|A
  · have Q : w =ᶠ[𝓝 x] fun _=>0 := by
      filter_upwards [continuous_norm.continuousAt.tendsto.eventually (Iio_mem_nhds A)] with y Y
      exact ite_eq_left Y.le
    exact continuousAt_const.congr Q.symm
  · have gx : g x=0 := actualOuterHeight_same_truncation_vanishes_below_threshold B u x (S x A)
    have wx : w x=0 := ite_eq_left A.le
    change ContinuousAt w x
    rw [Metric.continuousAt_iff]
    intro ε ε0
    obtain ⟨δ,δ0,H⟩ := (Metric.continuousAt_iff.mp (base A.ge)) ε ε0
    refine ⟨δ,δ0,fun {y} Y=>?_⟩
    have Q := H Y
    rw [Real.dist_eq,gx,sub_zero] at Q
    rw [Real.dist_eq,wx,sub_zero]
    change |if ‖y‖≤R₀ then 0 else g y|<ε
    split_ifs with X
    · rwa [abs_zero]
    · exact Q
  · have Q : w =ᶠ[𝓝 x] g := by
      filter_upwards [continuous_norm.continuousAt.tendsto.eventually (Ioi_mem_nhds A)] with y Y
      exact ite_eq_right Y.not_ge
    exact (base A.le).congr Q.symm

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuterHeight_same_truncation_vanishes_below_threshold
#print axioms EMClassification.Tod4.actualOuterHeight_same_zero_filled_truncation_continuous