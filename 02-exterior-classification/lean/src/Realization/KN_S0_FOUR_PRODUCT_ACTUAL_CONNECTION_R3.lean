import TOD2_REALIZATION_KN_S0_FOUR_PRODUCT_STENCIL_R3
import TOD2_REALIZATION_KN_S0_ACTUAL_TWO_BLOCK_DIFFERENTIALS_R7
import integration_tod3.StationaryActualErnstPrimitiveBox

/-! Read the inverse and Christoffel of the true product metric
from real coordinate derivatives. The sphere variable is q=-cosθ;
the arrangement (τ,r,q,φ) keeps its q and azimuth slots distinct. -/
namespace EMClassification.KNConverse
open Set Filter Function
open EMClassification.Tod3.StationaryPrimitive
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def seedPhysicalProductField (f s:ℝ→ℝ) : Cov2 :=
  fun x=>actualKNSeedProductMetric (f (axisRead 1 x)) (s (axisRead 2 x))

theorem seed_actual_chartPartial_of_axis_composition
    (f:ℝ→ℝ) (a:ℝ) (x:SpaceTimeModel) (i j:SeedIx)
    (h:HasDerivAt f a (axisRead i x)) :
    chartPartial (fun y=>f (axisRead i y)) x j=if j=i then a else 0 := by
  have T := h.hasFDerivAt.comp x (axisRead i).hasFDerivAt
  change fderiv ℝ (f ∘ (axisRead i)) x (eAxis j)=_
  rw [T.fderiv]
  change (axisRead i (eAxis j))*a=_
  by_cases e:j=i
  · subst j
    simp [axisRead,eAxis]
  · simp [axisRead,eAxis,e,Ne.symm e]

theorem seed_physical_product_actual_first
    (f s f' s':ℝ→ℝ) (x:SpaceTimeModel)
    (hf:HasDerivAt f (f' (axisRead 1 x)) (axisRead 1 x))
    (hs:HasDerivAt s (s' (axisRead 2 x)) (axisRead 2 x))
    (F:f (axisRead 1 x)≠0) (S:s (axisRead 2 x)≠0)
    (k i j:SeedIx) :
    chartPartial (fun y=>seedPhysicalProductField f s y i j) x k=
      seedFourFirst (f (axisRead 1 x)) (s (axisRead 2 x))
        (f' (axisRead 1 x)) (s' (axisRead 2 x)) k i j := by
  have f₀ : HasDerivAt (fun y:ℝ=> -f y) (-f' (axisRead 1 x)) (axisRead 1 x) := hf.neg
  have f₁ : HasDerivAt (fun y=>1/f y) (-f' (axisRead 1 x)/(f (axisRead 1 x))^2) (axisRead 1 x) := by
    simpa [knTwoBlockMetric,knTwoBlockMetricFirst] using
      kn_sZero_two_block_varying_metric_derivative (-1) (axisRead 1 x) f f' hf F 1 1
  have s₁ : HasDerivAt (fun y=>1/s y) (-s' (axisRead 2 x)/(s (axisRead 2 x))^2) (axisRead 2 x) := by
    simpa [knTwoBlockMetric,knTwoBlockMetricFirst] using
      kn_sZero_two_block_varying_metric_derivative 1 (axisRead 2 x) s s' hs S 1 1
  have Z : chartPartial (fun _:SpaceTimeModel=>(0:ℝ)) x k=0 := by simp [chartPartial]
  have hf₀ := seed_actual_chartPartial_of_axis_composition _ _ x 1 k f₀
  have hf₁ := seed_actual_chartPartial_of_axis_composition _ _ x 1 k f₁
  have hs₀ := seed_actual_chartPartial_of_axis_composition _ _ x 2 k hs
  have hs₁ := seed_actual_chartPartial_of_axis_composition _ _ x 2 k s₁
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [seedPhysicalProductField,actualKNSeedProductMetric,
      seedFourFirst,seedRadial,seedInner,knTwoBlockMetricFirst] at hf₀ hf₁ hs₀ hs₁ Z ⊢ <;>
    first | exact hf₀ | exact hf₁ | exact hs₀ | exact hs₁ | exact Z

theorem seed_physical_product_actual_Christoffel
    (f s f' s':ℝ→ℝ) (x:SpaceTimeModel)
    (hf:HasDerivAt f (f' (axisRead 1 x)) (axisRead 1 x))
    (hs:HasDerivAt s (s' (axisRead 2 x)) (axisRead 2 x))
    (F:f (axisRead 1 x)≠0) (S:s (axisRead 2 x)≠0) (k i j:SeedIx) :
    christoffel (seedPhysicalProductField f s) x k i j=
      seedFourGamma (f (axisRead 1 x)) (s (axisRead 2 x))
        (f' (axisRead 1 x)) (s' (axisRead 2 x)) k i j := by
  unfold christoffel
  have P := seed_physical_product_actual_first f s f' s' x hf hs F S
  simp_rw [P]
  have I : (seedPhysicalProductField f s x)⁻¹=
      actualKNSeedProductInverse (f (axisRead 1 x)) (s (axisRead 2 x)) :=
    kn_sZero_actual_product_metric_inverse _ _ F S
  rw [I]
  exact kn_seed_four_Christoffel_exact _ _ _ _ F S k i j

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.seed_actual_chartPartial_of_axis_composition
#print axioms EMClassification.KNConverse.seed_physical_product_actual_first
#print axioms EMClassification.KNConverse.seed_physical_product_actual_Christoffel
