import GEODESIC_ACTUAL_STATIONARY_ACCELERATION_R4
import TOD2_REALIZATION_ACTUAL_CHART_SMOOTH_SCALAR_AND_DIFFERENTIAL_R2

/-! Every actual tangent vector is the genuine derivative of one
short written line in the same chart, so scalar derivative identities
may be transported using the same curve rather than detached slots. -/
namespace EMClassification.ConverseGlue
open Function Set Filter
open scoped Manifold Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

variable {X:Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold STModel ∞ X]

theorem actual_true_written_affine_curve_realizes_the_same_tangent
    (x:X) (v:TVec x) :
    ∃ c:ℝ→X,c 0=x ∧ MDifferentiableAt RModel STModel c 0 ∧
      (show E from mfderiv RModel STModel c 0 (1:ℝ))=v := by
  let e:=extChartAt STModel x
  let a:=e x
  let w:=chartForward x x v
  have sx:x∈e.source:=mem_extChartAt_source x
  have ax:a∈e.target:=e.map_source sx
  let C:ℝ→L[ℝ]E:=ContinuousLinearMap.toSpanSingleton ℝ w
  let A:=fun t:ℝ=>a+C t
  let c:=e.symm∘A
  have A₀:A 0=a:=by simp [A]
  have c₀:c 0=x:=by change e.symm (A 0)=x;rw [A₀,e.left_inv sx]
  have L : HasFDerivAt A C 0 := C.hasFDerivAt.const_add a
  have B : MDifferentiableAt STModel STModel e.symm (A 0) := by
    rw [A₀]
    have H : ContMDiffAt STModel STModel ∞ e.symm a :=
      (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds ax)
    exact H.mdifferentiableAt (by simp)
  have L₀:MDifferentiableAt RModel STModel A 0:=
    mdifferentiableAt_iff_differentiableAt.mpr L.differentiableAt
  refine ⟨c,c₀,B.comp 0 L₀,?_⟩
  change mfderiv RModel STModel (e.symm∘A) 0 (1:ℝ)=v
  have Chain : (show E from mfderiv RModel STModel (e.symm∘A) 0 (1:ℝ)) =
      (show E from mfderiv STModel STModel e.symm (A 0) (mfderiv RModel STModel A 0 (1:ℝ))) :=
    mfderiv_comp_apply (0:ℝ) B L₀ (1:ℝ)
  have last : (show E from mfderiv STModel STModel e.symm (A 0) (mfderiv RModel STModel A 0 (1:ℝ)))=v := by
    have J : (show E→L[ℝ]E from mfderiv STModel STModel e.symm (A 0))=chartBackward x x := by
      exact congrArg (fun s:E=>(show E→L[ℝ]E from mfderiv STModel STModel e.symm s)) A₀
    have L1 : (show E from mfderiv RModel STModel A 0 (1:ℝ))=w := by
      rw [mfderiv_eq_fderiv,L.fderiv]
      change (1:ℝ) • w=w
      exact one_smul _ _
    exact (congrArg₂ (fun (D:E→L[ℝ]E) (u:E)=>D u) J L1).trans (chartBackward_forward x x sx v)
  exact Chain.trans last

omit [IsManifold STModel ∞ X] in
theorem actual_real_scalar_has_true_manifold_directional_derivative_along_same_curve
    (c:ℝ→X) (f:X→ℝ) (C:MDifferentiableAt RModel STModel c 0)
    (F:MDifferentiableAt STModel RModel f (c 0)) :
    HasDerivAt (f∘c)
      (mfderiv STModel RModel f (c 0) (mfderiv RModel STModel c 0 (1:ℝ))) 0 := by
  have H := (mdifferentiableAt_iff_differentiableAt.mp (F.comp 0 C)).hasFDerivAt.hasDerivAt
  apply H.congr_deriv
  rw [←mfderiv_eq_fderiv]
  exact mfderiv_comp_apply (0:ℝ) F C (1:ℝ)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_true_written_affine_curve_realizes_the_same_tangent
#print axioms EMClassification.ConverseGlue.actual_real_scalar_has_true_manifold_directional_derivative_along_same_curve
