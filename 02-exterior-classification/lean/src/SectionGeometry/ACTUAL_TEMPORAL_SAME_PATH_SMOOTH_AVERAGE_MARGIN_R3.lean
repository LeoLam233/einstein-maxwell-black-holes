import TOD4_S1_ACTUAL_TEMPORAL_VALUE_LOWER_SEMICONTINUOUS_R2
import TOD2_WEDGE_TEMPORAL_SMOOTHED_DIRECTIONAL_MARGIN_R2

open Set Filter Function MeasureTheory EMClassification.WedgeEdge
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

theorem actualS1_temporal_same_path_value_nonnegative_bounded
    {X : Type*} (P : TemporalPathLengthSystem X) (A : Set X) (C : ℝ) (C0 : 0≤C)
    (x : X) : 0≤temporalValue P A C x ∧ temporalValue P A C x≤P.lengthBound+C := by
  classical
  have N := temporal_value_well_bounded P A C C0 x
  have H : 0+(if x∈A then C else 0)∈temporalValueSet P A C x := ⟨x,0,P.reflect x,rfl⟩
  refine ⟨?_,?_⟩
  · have L := le_csSup N.2 H
    exact (show 0≤0+(if x∈A then C else 0) by split <;> linarith only [C0]).trans L
  · apply csSup_le N.1
    intro r R
    obtain ⟨a,u,V,E⟩ := R
    rw [E]
    split <;> linarith only [P.bounded V,C0]

/-- Strict growth of the actual path supremum survives the same
radial averaging. All integrability follows from boundedness and
the genuine scalar path value. The geometric work is the original
auxiliary parallel-transport family of displaced widened paths. -/
theorem actualS1_temporal_real_same_average_has_nonzero_future_margin
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (P : TemporalPathLengthSystem X) (A : Set X) (C : ℝ) (C0 : 0≤C)
    (vm : Measurable (temporalValue P A C)) (φ : ℝ→Z→X) (M : ∀ t,Measurable (φ t))
    (c d : ℝ)
    (path : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ᵐ z ∂μ,
      ∃ u,P.path (φ 0 z) (φ t z) u ∧ c*t≤u)
    (D : HasDerivAt (fun t=>∫ z,temporalValue P A C (φ t z) ∂μ) d 0) :
    c≤d := by
  let V := fun t z=>temporalValue P A C (φ t z)
  have I (t : ℝ) : Integrable (V t) μ :=
    (integrable_const (P.lengthBound+C)).mono'
      ((vm.comp (M t)).aestronglyMeasurable)
      (Eventually.of_forall (fun z=>by
        obtain ⟨A0,H⟩ := actualS1_temporal_same_path_value_nonnegative_bounded P A C C0 (φ t z)
        rw [Real.norm_eq_abs,abs_of_nonneg A0]
        exact H))
  apply temporal_actual_averaged_derivative_nonzero μ V d c (I 0) _ D
  filter_upwards [path] with t T
  refine ⟨I t,?_⟩
  filter_upwards [T] with z Z'
  obtain ⟨u,U,Q⟩ := Z'
  have H : V 0 z+c*t≤V 0 z+u := by linarith only [Q]
  exact H.trans (temporal_value_increases_by_actual_length P A C C0 U)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_temporal_same_path_value_nonnegative_bounded
#print axioms EMClassification.Tod4.actualS1_temporal_real_same_average_has_nonzero_future_margin