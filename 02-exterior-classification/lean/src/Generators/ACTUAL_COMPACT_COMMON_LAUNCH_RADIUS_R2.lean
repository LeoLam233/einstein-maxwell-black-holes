import TOD6_HORIZON_GENERATOR_UNIFORM_ANNULUS_EXCLUSION
import GEODESIC_ACTUAL_JOINT_EXP_R2

open Set Filter Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Compact normalized frames have one common open product radius.
This applies to the actual two geodesic launch states and the original
coordinate domains before using the inverse differential. -/
theorem horizon_generator_compact_frame_common_open_radius
    {P E : Type*} [TopologicalSpace P] [CompactSpace P] [NormedAddCommGroup E]
    (U : Set (E × P)) (hU : IsOpen U) (h0 : ∀ p : P, ((0:E),p) ∈ U) :
    ∃ ε > (0:ℝ), ∀ z : E, ‖z‖ < ε → ∀ p : P, (z,p) ∈ U := by
  obtain ⟨ε,hε,h⟩ := horizonGenerator_uniform_annulus_exclusion Uᶜ hU.isClosed_compl
    (fun p => by simpa only [Set.mem_compl_iff,not_not] using h0 p)
  exact ⟨ε,hε,fun z hz p => by simpa only [Set.mem_compl_iff,not_not] using h z hz p⟩

/-- The same common radii control actual chart membership, first and second
launch states, and any strict scalar cut such as g(T,T)>-χ/2. -/
theorem horizon_generator_two_launches_one_common_radius
    {P E : Type*} [TopologicalSpace P] [CompactSpace P] [NormedAddCommGroup E]
    {G : Cov2} {O : Set SpaceTimeModel} {o : SpaceTimeModel}
    (A : ActualChartIVP G O o)
    (w₀ w₁ : E × P → GeodesicState) (j : E × P → ℝ) (d : ℝ)
    (h₀ : Continuous w₀) (h₁ : Continuous w₁) (hj : Continuous j)
    (h : ∀ p : P, w₀ (0,p) ∈ A.domain ∧ w₁ (0,p) ∈ A.domain ∧ d < j (0,p)) :
    ∃ ε > (0:ℝ), ∀ z : E, ‖z‖ < ε → ∀ p : P,
      w₀ (z,p) ∈ A.domain ∧ w₁ (z,p) ∈ A.domain ∧ d < j (z,p) := by
  let U := w₀ ⁻¹' A.domain ∩ (w₁ ⁻¹' A.domain ∩ {z | d < j z})
  exact horizon_generator_compact_frame_common_open_radius U
    ((A.domain_open.preimage h₀).inter ((A.domain_open.preimage h₁).inter
      (isOpen_lt continuous_const hj))) h

end
end EMClassification
#print axioms EMClassification.horizon_generator_compact_frame_common_open_radius
#print axioms EMClassification.horizon_generator_two_launches_one_common_radius