import integration_tod3.SpinActualWeakDerivative
import integration_tod3.SpinActualSpatialVolumeAtlas

/-! A literal finite chart realization of the variational
tangent slots. Each component is the derivative of the
same height in the original inverse chart, multiplied by the
physical square partition. The block form then reads exactly
the sum of those physical local contractions. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section

variable {B ι : Type*} [TopologicalSpace B] [Fintype ι]

abbrev ActualFillingGradientSlots (ι : Type*) [Fintype ι] :=
  EuclideanSpace ℝ (ι×Ix3)

def actualFillingChartGradient (e : OpenPartialHomeomorph B SpaceModel)
    (u : B→ℝ) (x : B) (i : Ix3) : ℝ := by
  classical
  exact if x∈e.source then chartDirectional (endUnitAxis i) (u∘e.symm) (e x) else 0

def actualFillingWeightedGradient (e : ι→OpenPartialHomeomorph B SpaceModel)
    (β : ι→B→ℝ) (u : B→ℝ) (x : B) : ActualFillingGradientSlots ι :=
  WithLp.toLp 2 (fun p : ι×Ix3=>β p.1 x * actualFillingChartGradient (e p.1) u x p.2)

def actualFillingBlockCoeffApply (a : ι→Matrix Ix3 Ix3 ℝ)
    (v : ActualFillingGradientSlots ι) : ActualFillingGradientSlots ι :=
  WithLp.toLp 2 (fun p : ι×Ix3=>∑ j : Ix3,a p.1 p.2 j*v (p.1,j))

theorem actualFilling_actual_weighted_gradient_block_form
    (a : ι→Matrix Ix3 Ix3 ℝ) (e : ι→OpenPartialHomeomorph B SpaceModel)
    (β : ι→B→ℝ) (u v : B→ℝ) (x : B) :
    inner ℝ (actualFillingBlockCoeffApply a (actualFillingWeightedGradient e β u x))
      (actualFillingWeightedGradient e β v x)=
      ∑ k : ι,(β k x)^2*(∑ i : Ix3,∑ j : Ix3,
        a k i j*actualFillingChartGradient (e k) u x j*actualFillingChartGradient (e k) v x i) := by
  simp only [PiLp.inner_apply,Real.inner_apply]
  change (∑ p : ι×Ix3,(∑ j : Ix3,a p.1 p.2 j*
    (β p.1 x*actualFillingChartGradient (e p.1) u x j))*
    (β p.1 x*actualFillingChartGradient (e p.1) v x p.2))=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actualFilling_actual_block_ellipticity
    (a : ι→Matrix Ix3 Ix3 ℝ) (κ : ℝ)
    (E : ∀ k : ι,∀ v : Ix3→ℝ,κ*(∑ i : Ix3,(v i)^2)≤
      ∑ i : Ix3,∑ j : Ix3,a k i j*v j*v i)
    (v : ActualFillingGradientSlots ι) :
    κ*‖v‖^2≤ inner ℝ (actualFillingBlockCoeffApply a v) v := by
  simp only [EuclideanSpace.real_norm_sq_eq,PiLp.inner_apply,Real.inner_apply]
  change κ*(∑ p : ι×Ix3,(v p)^2)≤
    ∑ p : ι×Ix3,(∑ j : Ix3,a p.1 p.2 j*v (p.1,j))*v p
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  simp_rw [Finset.sum_mul]
  exact E k (fun i=>v (k,i))

theorem actualFilling_actual_same_global_energy_density
    (a : ι→Matrix Ix3 Ix3 ℝ) (e : ι→OpenPartialHomeomorph B SpaceModel)
    (β : ι→B→ℝ) (u v : B→ℝ) (x : B) (Q : ℝ)
    (unit : ∑ k : ι,(β k x)^2=1)
    (same : ∀ k : ι,β k x≠0→∑ i : Ix3,∑ j : Ix3,
      a k i j*actualFillingChartGradient (e k) u x j*actualFillingChartGradient (e k) v x i=Q) :
    inner ℝ (actualFillingBlockCoeffApply a (actualFillingWeightedGradient e β u x))
      (actualFillingWeightedGradient e β v x)=Q := by
  rw [actualFilling_actual_weighted_gradient_block_form]
  have point (k : ι) : (β k x)^2*(∑ i : Ix3,∑ j : Ix3,
      a k i j*actualFillingChartGradient (e k) u x j*actualFillingChartGradient (e k) v x i)
        =(β k x)^2*Q := by
    by_cases h : β k x=0
    · simp only [h,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul]
    · rw [same k h]
  simp_rw [point]
  rw [←Finset.sum_mul,unit,one_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_actual_weighted_gradient_block_form
#print axioms EMClassification.Tod4.actualFilling_actual_block_ellipticity
#print axioms EMClassification.Tod4.actualFilling_actual_same_global_energy_density
