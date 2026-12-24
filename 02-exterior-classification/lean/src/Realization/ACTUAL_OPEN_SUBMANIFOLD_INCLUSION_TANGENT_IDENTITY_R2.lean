
import TOD2_REALIZATION_ACTUAL_GLOBAL_SMOOTH_HOMEOMORPH_TRANSPORT_EQUIV_R2

/-! Restriction to a genuine open set leaves the original
manifold tangent model and the inclusion differential unchanged. -/
namespace EMClassification.ConverseGlue
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

variable {E H M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I:ModelWithCorners ℝ E H} [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
theorem original_actual_open_manifold_subtype_inclusion_owns_identity_mfderiv
    (U:Opens M) (z:U) :
    (mfderiv I I (Subtype.val:U→M) z:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E := by
  let a:=extChartAt I z
  let b:=extChartAt I z.val
  let p:U→M:=Subtype.val
  have eq : (a:U→E)=b∘p:=by funext x; rfl
  have P:MDifferentiableAt I I p z:=
    ((contMDiff_subtype_val (I:=I) (U:=U) (n:=∞)).contMDiffAt).mdifferentiableAt (by simp)
  have B:MDifferentiableAt I (modelWithCornersSelf ℝ E) b z.val:=
    ((contMDiffOn_extChartAt (I:=I) (n:=∞) (x:=z.val)).contMDiffAt
      (by simpa only [extChartAt_source] using (extChartAt_source_mem_nhds (I:=I) z.val))).mdifferentiableAt (by simp)
  have id₀:(mfderiv I (modelWithCornersSelf ℝ E) a z:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E:=
    mfderiv_extChartAt_self (I:=I) (x:=z)
  have id₁:(mfderiv I (modelWithCornersSelf ℝ E) b z.val:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E:=
    mfderiv_extChartAt_self (I:=I) (x:=z.val)
  apply ContinuousLinearMap.ext
  intro u
  have d:=mfderiv_comp_apply z B P u
  have r:=congrArg (fun f:U→E=>(mfderiv I (modelWithCornersSelf ℝ E) f z u:E)) eq
  have l:=congrArg (fun L:E→L[ℝ]E=>L u) id₀
  have re:=congrArg (fun L:E→L[ℝ]E=>L (mfderiv I I p z u)) id₁
  exact (r.trans (d.trans re)).symm.trans l

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_open_manifold_subtype_inclusion_owns_identity_mfderiv
