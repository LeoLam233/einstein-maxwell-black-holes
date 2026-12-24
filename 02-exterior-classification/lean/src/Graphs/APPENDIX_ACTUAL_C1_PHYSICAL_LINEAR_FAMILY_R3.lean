import TOD4_GRAPH_APPENDIX_ACTUAL_C1_FROM_QUOTIENTS_R3
import TOD4_GRAPH_APPENDIX_ACTUAL_LOCAL_LINEAR_DATA
import TOD4_GRAPH_APPENDIX_ACTUAL_COMPACT_CHORD_LOADS_R3
/-! The same original graph gets a C¹,α derivative by the true
uniform difference quotients. The step and axis vary after the
Hölder constants have been chosen. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators
noncomputable section

theorem actualGraph_difference_quotient_lipschitz
    (u : SpaceModel→ℝ) (L : NNReal) (hu : LipschitzWith L u) (e : SpaceModel) (h : ℝ) :
    LipschitzWith ⟨2*(L:ℝ)*|h⁻¹|,by positivity⟩ (actualGraphDifferenceQuotient u e h) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have P := hu.dist_le_mul (x+h • e) (y+h • e)
  have Q := hu.dist_le_mul x y
  rw [Real.dist_eq,dist_add_right] at P
  rw [Real.dist_eq] at Q
  rw [Real.dist_eq]
  have e' : actualGraphDifferenceQuotient u e h x-actualGraphDifferenceQuotient u e h y=
      ((u (x+h • e)-u (y+h • e))-(u x-u y))*h⁻¹ := by
    simp only [actualGraphDifferenceQuotient,div_eq_mul_inv]
    ring
  rw [e',abs_mul]
  change _≤(2*(L:ℝ)*|h⁻¹|)*dist x y
  exact (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add P Q)) (abs_nonneg (h⁻¹))).trans_eq
    (by ring)

theorem actualGraph_same_C1_from_physical_linear_family
    (u : SpaceModel→ℝ) (L : NNReal) (hu : LipschitzWith L u)
    (z : SpaceModel) (R ell0 B H : ℝ) (hR : 0<R) (hR₁ : R≤1)
    (hell0 : 0<ell0) (hB : 0≤B) (hH : 0<H)
    (data : ∀ k : Ix3,∀ h : ℝ,0 < |h| → |h|<H →
      Nonempty (ActualGraphLocalLinearWeakData
        (actualGraphDifferenceQuotient u (endUnitAxis k) h) (closedBall z (2*R)) ell0 B)) :
    ∃ α C : ℝ,0<α ∧ α<1 ∧ 0≤C ∧ ∃ V : SpaceModel→Ix3→ℝ,
      (∀ x∈ball z (R/2),HasFDerivAt u (actualGraphDerivativeAssemble V x) x) ∧
      ∀ x∈ball z (R/2),∀ y∈ball z (R/2),∀ i : Ix3,|V x i-V y i|≤C*(dist x y)^α := by
  obtain ⟨α,C,hα,hα₁,hC,D⟩ := actualGraph_uniform_local_linear_holder ell0 B (L:ℝ) R
    hell0 hB L.coe_nonneg hR hR₁
  refine ⟨α,C,hα,hα₁,hC,?_⟩
  apply actualGraph_Holder_quotients_give_same_C1 u L hu (ball z (R/2)) isOpen_ball α C hα hC
  intro i
  have hW : ∀ᶠ h : ℝ in 𝓝[≠] 0,|h|<H := by
    apply nhdsWithin_le_nhds
    exact continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using hH))
  have hN : ∀ᶠ h : ℝ in 𝓝[≠] 0,h≠0 := self_mem_nhdsWithin
  filter_upwards [hW,hN] with h hH' hN' x hx y hy
  obtain ⟨s⟩ := data i h (abs_pos.mpr hN') hH'
  let w := actualGraphDifferenceQuotient u (endUnitAxis i) h
  have wBound (x₀ : SpaceModel) : |w x₀|≤(L:ℝ) := by
    have H := actualGraph_difference_quotient_lipschitz_bound u L hu x₀ (endUnitAxis i) h hN'
    rw [endUnitAxis_basis,(EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i,mul_one] at H
    simpa only [w,endUnitAxis_basis] using H
  have E := D w _ z _ (actualGraph_difference_quotient_lipschitz u L hu _ h)
    wBound (Subset.rfl) s y hy x hx
  simpa only [dist_eq_norm,w] using E

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_difference_quotient_lipschitz
#print axioms EMClassification.Tod4.actualGraph_same_C1_from_physical_linear_family
