import TOD4_GRAPH_ACTUAL_FILLING_SMOOTH_CORE_LINEAR_JET_R10
import TOD4_GRAPH_ACTUAL_PHYSICAL_ATLAS_DENSITY_PRICE

/-! The actual localized smooth core has one and the same
first derivative: the weighted chart jet plus the cutoff
derivative times the unweighted scalar. This is the physical
H¹ price entering the true finite cube approximation. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section

variable {B ι : Type*} [TopologicalSpace B] [Fintype ι]

theorem actualFilling_localized_core_gradient_exact
    (e : ι→OpenPartialHomeomorph B SpaceModel) (β : ι→B→ℝ) (u : B→ℝ)
    (k : ι) (i : Ix3) (x : B) (hx : x∈(e k).source)
    (p : DifferentiableAt ℝ (β k∘(e k).symm) (e k x))
    (q : DifferentiableAt ℝ (u∘(e k).symm) (e k x)) :
    chartDirectional (endUnitAxis i) ((β k*u)∘(e k).symm) (e k x)=
      (actualFillingWeightedGradient e β u x) (k,i)+
      u x*chartDirectional (endUnitAxis i) (β k∘(e k).symm) (e k x) := by
  classical
  let v := e k
  have hback : (e k).symm (e k x)=x := (e k).left_inv hx
  have W : (actualFillingWeightedGradient e β u x) (k,i)=
      β k x*chartDirectional (endUnitAxis i) (u∘v.symm) (v x) := by
    change β k x*actualFillingChartGradient v u x i=_
    unfold actualFillingChartGradient
    rw [ite_eq_left hx]
  rw [W]
  change fderiv ℝ ((β k∘v.symm)*(u∘v.symm)) (v x) (endUnitAxis i)=_
  rw [fderiv_mul p q]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,Function.comp_apply,chartDirectional]
  rw [hback]

theorem actualFilling_localized_core_gradient_squared_price
    (e : ι→OpenPartialHomeomorph B SpaceModel) (β : ι→B→ℝ) (u : B→ℝ)
    (k : ι) (i : Ix3) (x : B) (hx : x∈(e k).source)
    (p : DifferentiableAt ℝ (β k∘(e k).symm) (e k x))
    (q : DifferentiableAt ℝ (u∘(e k).symm) (e k x))
    (cβ : ℝ)
    (P : |chartDirectional (endUnitAxis i) (β k∘(e k).symm) (e k x)|≤cβ) :
    (chartDirectional (endUnitAxis i) ((β k*u)∘(e k).symm) (e k x)) ^ 2 ≤ 
      2 * (‖actualFillingWeightedGradient e β u x‖ ^ 2) + 2 * cβ ^ 2 * (u x) ^ 2 := by
  rw [actualFilling_localized_core_gradient_exact e β u k i x hx p q]
  let v := actualFillingWeightedGradient e β u x
  let d : ℝ := chartDirectional (endUnitAxis i) (β k∘(e k).symm) (e k x)
  have G : (v (k,i)) ^ 2 ≤ ‖v‖^2 := by
    have B := PiLp.norm_apply_le v (k,i)
    rw [Real.norm_eq_abs] at B
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) B 2
  have D : d ^ 2 ≤ cβ^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) P 2
  have U := mul_le_mul_of_nonneg_left D (sq_nonneg (u x))
  change (v (k,i)+u x*d) ^ 2 ≤ _
  nlinarith only [G,U,sq_nonneg (v (k,i)-u x*d)]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_localized_core_gradient_exact
#print axioms EMClassification.Tod4.actualFilling_localized_core_gradient_squared_price
