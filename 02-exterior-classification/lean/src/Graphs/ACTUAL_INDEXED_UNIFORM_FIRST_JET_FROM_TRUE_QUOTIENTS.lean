import TOD4_GRAPH_APPENDIX_ACTUAL_C1_PHYSICAL_LINEAR_FAMILY_R3
import TOD4_SCHAUDER_ACTUAL_HOLDER_SCALAR_ARITHMETIC_R2

/-! Use one ellipticity, chord budget, radius and Lipschitz
bound before quantifying the whole graph sequence. In
particular the C¹,α constants do not depend on pre-existing
Hessian estimates for the scaled outer heights. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_same_indexed_uniform_first_jet_without_hessian_budget
    {J : Type*} (u : J→SpaceModel→ℝ) (L : NNReal) (hu : ∀ n,LipschitzWith L (u n))
    (z : SpaceModel) (R ell B H : ℝ) (R₀ : 0<R) (R₁ : R≤1)
    (ell₀ : 0<ell) (B₀ : 0≤B) (H₀ : 0<H)
    (data : ∀ n k,∀ h : ℝ,0 < |h| → |h| < H →
      Nonempty (ActualGraphLocalLinearWeakData
        (actualGraphDifferenceQuotient (u n) (endUnitAxis k) h)
        (closedBall z (2*R)) ell B)) :
    ∃ α C : ℝ,0<α ∧ α<1 ∧ 0≤C ∧
      ∀ n i,ActualGraphLocalScalarHolderBound (ball z (R/2)) α C
        (graphDir (endUnitAxis i) (u n)) := by
  obtain ⟨α,C,hα,hα₁,hC,D⟩ := actualGraph_uniform_local_linear_holder ell B (L:ℝ) R
    ell₀ B₀ L.coe_nonneg R₀ R₁
  refine ⟨α,max (L:ℝ) C,hα,hα₁,(L.coe_nonneg.trans (le_max_left _ _)),?_⟩
  intro n
  have v := actualGraph_Holder_quotients_give_same_C1 (u n) L (hu n) (ball z (R/2)) isOpen_ball
    α C hα hC
  obtain ⟨W,Wd,Wh⟩ := v (by
    intro i
    have hW : ∀ᶠ h : ℝ in 𝓝[≠] 0,|h|<H := by
      apply nhdsWithin_le_nhds
      exact continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using H₀))
    have hN : ∀ᶠ h : ℝ in 𝓝[≠] 0,h≠0 := self_mem_nhdsWithin
    filter_upwards [hW,hN] with h hH' hN' x hx y hy
    obtain ⟨s⟩ := data n i h (abs_pos.mpr hN') hH'
    let w := actualGraphDifferenceQuotient (u n) (endUnitAxis i) h
    have wBound (x₀ : SpaceModel) : |w x₀|≤(L:ℝ) := by
      have Q := actualGraph_difference_quotient_lipschitz_bound (u n) L (hu n) x₀ (endUnitAxis i) h hN'
      rw [endUnitAxis_basis,(EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i,mul_one] at Q
      simpa only [w,endUnitAxis_basis] using Q
    have E := D w _ z _ (actualGraph_difference_quotient_lipschitz (u n) L (hu n) _ h)
      wBound (Subset.rfl) s y hy x hx
    simpa only [dist_eq_norm,w] using E)
  have Rw (x : SpaceModel) (X : x∈ball z (R/2)) (i : Ix3) :
      graphDir (endUnitAxis i) (u n) x=W x i := by
    unfold graphDir
    rw [(Wd x X).fderiv,actualGraphDerivativeAssemble_reads,Finset.sum_eq_single i]
    · have eq : endUnitAxis i i=1 := by simp [endUnitAxis]
      rw [eq,one_mul]
    · intro j _ hj
      have eq : endUnitAxis i j=0 := by simp [endUnitAxis,Ne.symm hj]
      rw [eq,zero_mul]
    · simp
  intro i
  refine ⟨?_,?_⟩
  · intro x X
    change |fderiv ℝ (u n) x (endUnitAxis i)|≤max (L:ℝ) C
    have axis : ‖endUnitAxis i‖=1 := by
      rw [endUnitAxis_basis]
      exact (EuclideanSpace.basisFun Ix3 ℝ).orthonormal.norm_eq_one i
    have E := ContinuousLinearMap.le_opNorm (fderiv ℝ (u n) x) (endUnitAxis i)
    rw [axis,mul_one,Real.norm_eq_abs] at E
    exact E.trans ((norm_fderiv_le_of_lipschitz ℝ (x₀:=x) (hu n)).trans (le_max_left _ _))
  · intro x X y Y
    rw [Rw x X i,Rw y Y i]
    exact ((by simpa only [dist_eq_norm] using Wh x X y Y i :
      |W x i-W y i|≤C*‖x-y‖^α)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_indexed_uniform_first_jet_without_hessian_budget
