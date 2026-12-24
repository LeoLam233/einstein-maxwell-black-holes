import DOC_ACTUAL_NULL_ENERGY_CORE_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- The horizontal covectors of the timelike coordinate box have
strictly positive inverse metric. Here X is the actual metric dual
of the covector, not a chosen Euclidean gradient. -/
theorem timelike_annihilator_inverse_positive
    (g : MetricField M) (hL : LorentzSignature g) (p : M)
    (v X : TVec p) (η : TVec p →L[ℝ] ℝ)
    (hv : g p v v < 0) (hη : η ≠ 0) (hAnn : η v = 0)
    (hDual : ∀ w, g p X w = η w) :
    0 < g p X X := by
  have hX : X ≠ 0 := by
    intro h
    apply hη
    ext w
    have hh := (hDual w).symm
    rw [h,map_zero,zero_apply] at hh
    exact hh
  have hperp : g p X v = 0 := (hDual v).trans hAnn
  by_contra! h
  exact (not_lt_of_ge (actualLorentz_causalPerp_nonnegative g hL p X v hX h hperp)) hv

end EMClassification

#print axioms EMClassification.timelike_annihilator_inverse_positive
