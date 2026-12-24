import TOD4_REAL_GRAPH_SEGMENT_MONOTONE_R2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Using the difference itself as the test on the closed filled orbit
space gives the strictly positive local energy unless the two actual
graph conormals agree. This is the coercive part of uniqueness and the
reflection argument, not a comparison based on timelikeness of T. -/
namespace EMClassification.Tod4
open Set MeasureTheory Filter
open scoped Manifold Topology
noncomputable section

variable {M X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace X] [MeasurableSpace X]

theorem integral_nonnegative_continuous_zero_pointwise
    (μ : Measure X) (f : X → ℝ)
    (hSupport : ∀ U : Set X, IsOpen U → U.Nonempty → μ U ≠ 0)
    (hCont : Continuous f) (hNonneg : ∀ x, 0 ≤ f x) (hInt : Integrable f μ)
    (hZero : ∫ x, f x ∂μ = 0) (x : X) :
    f x = 0 := by
  have hAe : ∀ᵐ y ∂μ, f y = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hNonneg) hInt).mp hZero
  rw [ae_iff] at hAe
  by_contra! hne
  let U : Set X := {y | 0 < f y}
  have hU : IsOpen U := isOpen_lt continuous_const hCont
  have hx : x ∈ U := lt_of_le_of_ne (hNonneg x) (Ne.symm hne)
  have hn : μ U = 0 := measure_mono_null (fun y hy => ne_of_gt hy) hAe
  exact hSupport U hU ⟨x,hx⟩ hn

def actualGraphWeakDifference
    (g : MetricField M) (q : X → M) (m : X → ℝ)
    (α η : (y : X) → TVec (q y)) (y : X) : ℝ :=
  trueGraphFluxLine g (q y) (m y) (α y) (η y) 1 -
    trueGraphFluxLine g (q y) (m y) (α y) (η y) 0

theorem graphDifference_of_two_weak_equals
    (μ : Measure X) (g : MetricField M) (hLor : LorentzSignature g)
    (q : X → M) (m : X → ℝ) (T α η : (y : X) → TVec (q y))
    (hSupport : ∀ U : Set X, IsOpen U → U.Nonempty → μ U ≠ 0)
    (hMass : ∀ y, 0 < m y)
    (hT : ∀ y, g (q y) (α y) (T y) = 1)
    (hη : ∀ y, g (q y) (η y) (T y) = 0)
    (hAdmissible : ∀ y, ∀ t ∈ Icc (0:ℝ) 1,
      0 < -g (q y) (α y-t • η y) (α y-t • η y))
    (hC : Continuous (actualGraphWeakDifference g q m α η))
    (hI₀ : Integrable (fun y => trueGraphFluxLine g (q y) (m y) (α y) (η y) 0) μ)
    (hI₁ : Integrable (fun y => trueGraphFluxLine g (q y) (m y) (α y) (η y) 1) μ)
    (hEq₀ : ∫ y, trueGraphFluxLine g (q y) (m y) (α y) (η y) 0 ∂μ = 0)
    (hEq₁ : ∫ y, trueGraphFluxLine g (q y) (m y) (α y) (η y) 1 ∂μ = 0) :
    ∀ y, η y = 0 := by
  let f := actualGraphWeakDifference g q m α η
  have hPos (y : X) (hy : η y ≠ 0) : 0 < f y := sub_pos.mpr
    (trueGraphFluxLine_strictAlongAdmissibleSegment g hLor (q y) (m y) (T y) (α y) (η y)
      (hMass y) (hT y) (hη y) hy (hAdmissible y))
  have hNon (y : X) : 0 ≤ f y := by
    by_cases h : η y = 0
    · simp [f,actualGraphWeakDifference,trueGraphFluxLine,h]
    · exact (hPos y h).le
  have hInt : Integrable f μ := hI₁.sub hI₀
  have hZero : ∫ y, f y ∂μ = 0 := by
    unfold f actualGraphWeakDifference
    rw [integral_sub hI₁ hI₀,hEq₁,hEq₀,sub_zero]
  intro y
  by_contra! h
  exact (hPos y h).ne' (integral_nonnegative_continuous_zero_pointwise μ f hSupport hC hNon hInt hZero y)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.integral_nonnegative_continuous_zero_pointwise
#print axioms EMClassification.Tod4.graphDifference_of_two_weak_equals
