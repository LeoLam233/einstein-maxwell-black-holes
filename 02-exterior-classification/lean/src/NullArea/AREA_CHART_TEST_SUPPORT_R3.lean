import NULL_AREA_GRADIENT_READ
import NULL_AREA_DIVERGENCE_PRODUCT_RULE_R6
import HORIZON_ACTUAL_SMOOTH_CUTOFF_R2

open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

theorem nullArea_chartGradient_zero_of_test_nhds {G : Cov2} {φ : SpaceTimeModel → ℝ}
    {x : SpaceTimeModel} (h : φ =ᶠ[𝓝 x] (0 : SpaceTimeModel → ℝ)) :
    chartGradient G φ x = 0 := by
  have hz : fderiv ℝ φ x = 0 :=
    ((hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq h).fderiv
  unfold chartGradient
  simp only [chartPartial,hz,zero_apply]
  change WithLp.toLp 2 ((G x)⁻¹.mulVec (0 : Ix4 → ℝ)) = 0
  rw [Matrix.mulVec_zero]
  rfl

theorem nullArea_chartVectorDivergence_zero_of_field_nhds {G : Cov2}
    {V : SpaceTimeModel → SpaceTimeModel} {x : SpaceTimeModel}
    (h : V =ᶠ[𝓝 x] (0 : SpaceTimeModel → SpaceTimeModel)) : chartVectorDivergence G V x = 0 := by
  have hx : V x = 0 := h.eq_of_nhds
  have hd (i : Fin 4) : fderiv ℝ (fun z => V z i) x = 0 := by
    have hi : (fun z => V z i) =ᶠ[𝓝 x] (0 : SpaceTimeModel → ℝ) := by
      filter_upwards [h] with y hy
      rw [show V y = 0 from hy]
      rfl
    exact ((hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq hi).fderiv
  unfold chartVectorDivergence
  apply Finset.sum_eq_zero
  intro i _
  rw [chartPartial,hd,hx,zero_apply,zero_add]
  apply Finset.sum_eq_zero
  intro j _
  change _ * (0:ℝ) = 0
  rw [mul_zero]

/-- Both original local tested fields vanish outside the topological
support of the scalar cutoff, so the complete local graph formula
can restrict to compact test support. -/
theorem nullArea_chartTest_support (G : Cov2) (φ : SpaceTimeModel → ℝ) :
    support (chartGradient G φ) ⊆ tsupport φ ∧
    support (chartVectorDivergence G (chartGradient G φ)) ⊆ tsupport φ := by
  constructor
  · intro x hx
    by_contra hh
    exact hx (nullArea_chartGradient_zero_of_test_nhds (notMem_tsupport_iff_eventuallyEq.mp hh))
  · intro x hx
    by_contra hh
    have hv : chartGradient G φ =ᶠ[𝓝 x] (0 : SpaceTimeModel → SpaceTimeModel) := by
      filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hh] with y hy
      exact nullArea_chartGradient_zero_of_test_nhds (notMem_tsupport_iff_eventuallyEq.mp hy)
    exact hx (nullArea_chartVectorDivergence_zero_of_field_nhds hv)

end
end EMClassification
#print axioms EMClassification.nullArea_chartTest_support
