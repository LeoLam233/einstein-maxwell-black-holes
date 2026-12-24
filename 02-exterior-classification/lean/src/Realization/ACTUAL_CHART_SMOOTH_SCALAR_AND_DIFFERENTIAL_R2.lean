import DOC_SWEEP_PHYSICAL_SLOTS_R2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! The scalar observable and its actual directional derivative are
both smooth through a genuine written inverse chart. The derivative
here is literally the manifold differential on the same chart leg. -/
namespace EMClassification
open Set Function
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

variable {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]

theorem actual_native_scalar_observable_and_directional_derivative_in_chart
    (q:M→ℝ) (Q:ContMDiff STModel RModel ∞ q)
    (p:M) (z u:SpaceTimeModel) (Z:z∈(extChartAt STModel p).target) :
    let e:=extChartAt STModel p
    let f:=q∘e.symm
    ContDiffAt ℝ ∞ f z∧
    ContDiffAt ℝ ∞ (fun x=>fderiv ℝ f x u) z∧
    fderiv ℝ f z u=mfderiv STModel RModel q (e.symm z) (mfderiv STModel STModel e.symm z u) := by
  intro e f
  let S:=e.target
  have D₁ : ContMDiffOn STModel STModel ∞ e.symm S := contMDiffOn_extChartAt_symm p
  have I : S∈𝓝 z := (isOpen_extChartAt_target p).mem_nhds Z
  have D : ContMDiffAt STModel STModel ∞ e.symm z := D₁.contMDiffAt I
  have H : ContMDiffAt STModel RModel ∞ f z := Q.contMDiffAt.comp z D
  have C : ContDiffAt ℝ ∞ f z := H.contDiffAt
  refine ⟨C,((C.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const),?_⟩
  have E := mfderiv_comp z (Q.contMDiffAt.mdifferentiableAt (by simp)) (D.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at E
  exact congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L u) E

end
end EMClassification
#print axioms EMClassification.actual_native_scalar_observable_and_directional_derivative_in_chart
