import TOD2_REALIZATION_KN_S0_PRODUCT_EXACT_ELECTROVAC_R8
import TOD2_REALIZATION_KN_S0_TRUE_COROTATING_CHART_R4

/-! The physical seed shifted to the corotating angle has smooth
metric slots and determinant −1 on the entire off-axis open chart.
These are the real prerequisites of Ricci's change-of-chart rule. -/
namespace EMClassification.KNConverse
open Set Filter Function
open EMClassification.Tod3.StationaryPrimitive
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_sZero_exact_product_determinant (f s:ℝ) (F:f≠0) (S:s≠0) :
    (actualKNSeedProductMetric f s).det= -1 := by
  unfold actualKNSeedProductMetric
  rw [Matrix.det_diagonal]
  simp [Fin.prod_univ_four]
  field_simp [F,S]

theorem kn_sZero_exact_product_symm (f s:ℝ) :
    (actualKNSeedProductMetric f s).transpose=actualKNSeedProductMetric f s := by
  unfold actualKNSeedProductMetric
  exact Matrix.diagonal_transpose _

theorem kn_sZero_actual_product_coefficients_smooth_and_det (P:Parameters) :
    let O := actualKNPositiveOrientationBox (outer P)
    let G := seedPhysicalProductField (radialDelta P) seedPhysicalSpinIndependentSphere
    (∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) O) ∧
      (∀ y∈O,(G y).det= -1) ∧ (∀ y,(G y).transpose=G y) := by
  let O := actualKNPositiveOrientationBox (outer P)
  let G := seedPhysicalProductField (radialDelta P) seedPhysicalSpinIndependentSphere
  let d := fun y:SpaceTimeModel=>radialDelta P (axisRead 1 y)
  let S := fun y:SpaceTimeModel=>seedPhysicalSpinIndependentSphere (axisRead 2 y)
  have D (y:SpaceTimeModel) (hy:y∈O) : d y≠0 :=
    (kn_original_bl_exterior_positivity_and_radial_cap P (axisRead 1 y) 0 hy.1 (by norm_num) (by norm_num)).2.1.ne'
  have Q (y:SpaceTimeModel) (hy:y∈O) : S y≠0 := by
    have W : (-1:ℝ)<axisRead 2 y ∧ axisRead 2 y<1 := hy.2
    have B := mul_pos (sub_pos.mpr W.2) (by linarith only [W.1] : 0<1+axisRead 2 y)
    change 1-(axisRead 2 y)^2≠0
    exact (by nlinarith only [B] : 0<1-(axisRead 2 y)^2).ne'
  refine ⟨?_,fun y hy=>kn_sZero_exact_product_determinant _ _ (D y hy) (Q y hy),
    fun y=>kn_sZero_exact_product_symm _ _⟩
  intro i j y hy
  have r : ContDiffAt ℝ ∞ (axisRead 1) y := (axisRead 1).contDiff.contDiffAt
  have q : ContDiffAt ℝ ∞ (axisRead 2) y := (axisRead 2).contDiff.contDiffAt
  have dC : ContDiffAt ℝ ∞ d y :=
    (((r.pow 2).add contDiffAt_const).sub (contDiffAt_const.mul r)).add contDiffAt_const
  have sC : ContDiffAt ℝ ∞ S y := contDiffAt_const.sub (q.pow 2)
  have nC : ContDiffAt ℝ ∞ (fun z=> -d z) y := dC.neg
  have D1 : ContDiffAt ℝ ∞ (fun z=>(d z)⁻¹) y := dC.inv (D y hy)
  have S1 : ContDiffAt ℝ ∞ (fun z=>(S z)⁻¹) y := sC.inv (Q y hy)
  have Z : ContDiffAt ℝ ∞ (fun _:SpaceTimeModel=>(0:ℝ)) y := contDiffAt_const
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ ∞ (fun z=>actualKNSeedProductMetric (d z) (S z) i j) y
  fin_cases i <;> fin_cases j <;> simp [actualKNSeedProductMetric] <;>
    first | exact dC | exact sC | exact nC | exact D1 | exact S1 | exact Z

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_sZero_exact_product_determinant
#print axioms EMClassification.KNConverse.kn_sZero_actual_product_coefficients_smooth_and_det
