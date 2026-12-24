import TOD4_SCHAUDER_ACTUAL_UNIFORM_COMMON_HOLDER_HESSIAN
import TOD4_GRAPH_APPENDIX_ACTUAL_ITERATED_AFFINE_ROWS_R4

/-! True written weak jets and ordinary Hessians scale together.
Normalizing data for the fixed compact elliptic inverse adds no
new derivative or integrability assumption. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

theorem actualFilling_same_written_weak_derivative_scalar_scale
    (μ : Measure SpaceModel) (O : Opens SpaceModel) (e : SpaceModel)
    (u v : SpaceModel→ℝ) (a : ℝ) (H : TestedWeakDerivative μ O e u v) :
    TestedWeakDerivative μ O e (fun x=>a*u x) (fun x=>a*v x) := by
  intro φ T
  change (∫ x,φ x*(a*v x) ∂μ)= -(∫ x,chartDirectional e φ x*(a*u x) ∂μ)
  have F (x : SpaceModel) : φ x*(a*v x)=a*(φ x*v x) := by ring
  have G (x : SpaceModel) : chartDirectional e φ x*(a*u x)=a*(chartDirectional e φ x*u x) := by ring
  simp_rw [F,G]
  rw [integral_const_mul,integral_const_mul,H φ T,mul_neg]

theorem actualFilling_same_written_Hessian_scalar_scale
    (O : Set SpaceModel) (Oo : IsOpen O) (u : SpaceModel→ℝ) (k : ℝ)
    (U : ContDiffOn ℝ 2 u O) (x : SpaceModel) (hx : x∈O) (i j : Ix3) :
    graphCoreHessian (fun y=>k*u y) x i j=k*graphCoreHessian u x i j := by
  let v := actualGraphAxisDerivative j u
  have ep : (1:WithTop ENat)+1=2 := by norm_num
  have V : ContDiffOn ℝ 1 v O :=
    actualGraph_axis_derivative_local_regular O Oo j u 1 (by rw [ep]; exact U)
  have E : (actualGraphAxisDerivative j (fun y=>k*u y))=ᶠ[𝓝 x] (fun y=>k*v y) := by
    filter_upwards [Oo.eventually_mem hx] with y hy
    have D := (U.contDiffAt (Oo.mem_nhds hy)).differentiableAt
      (by norm_num : (2 : WithTop ENat)≠0)
    change (fderiv ℝ (k • u) y) (endUnitAxis j)=k*(fderiv ℝ u y) (endUnitAxis j)
    rw [fderiv_const_smul D,smul_apply,smul_eq_mul]
  change (fderiv ℝ (actualGraphAxisDerivative j (fun y=>k*u y)) x) (endUnitAxis i)=
    k*(fderiv ℝ v x) (endUnitAxis i)
  have D := (V.contDiffAt (Oo.mem_nhds hx)).differentiableAt (by norm_num : (1 : WithTop ENat)≠0)
  rw [E.fderiv_eq]
  change (fderiv ℝ (k • v) x) (endUnitAxis i)=_
  rw [fderiv_const_smul D,smul_apply,smul_eq_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_same_written_weak_derivative_scalar_scale
#print axioms EMClassification.Tod4.actualFilling_same_written_Hessian_scalar_scale
