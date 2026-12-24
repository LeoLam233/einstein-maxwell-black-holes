import TOD2_REALIZATION_KN_ACTUAL_PUBLISHED_ATLAS_AND_MANIFOLD_R2
import TOD2_REALIZATION_ACTUAL_SMOOTH_OPEN_EMBEDDING_TANGENT_EQUIV_R3

/-! Installing the original open-gluing inclusions commutes with
the fixed published linear change of all four axes. The resulting
tangent equivalence is the genuine manifold differential, not an
independent native matrix choice. -/
namespace EMClassification.ConverseGlue
open Set Function Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

variable {Y Z E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Y] [TopologicalSpace Z] [ChartedSpace E Y] [ChartedSpace E Z]

theorem original_installed_open_chart_keeps_exact_linear_receiving_member
    (L:E≃L[ℝ]F) (f:Y→Z) (hf:IsOpenEmbedding f) (x:Y)
    (ad:installedOpenChart (E:=E) f hf x∈atlas E Z) :
    let _ : ChartedSpace F Y:=actualLinearReceivingChartedSpace L
    let _ : ChartedSpace F Z:=actualLinearReceivingChartedSpace L
    installedOpenChart (E:=F) f hf x∈atlas F Z := by
  let _ : ChartedSpace F Y:=actualLinearReceivingChartedSpace L
  let _ : ChartedSpace F Z:=actualLinearReceivingChartedSpace L
  let K:=L.toHomeomorph.toOpenPartialHomeomorph
  change installedOpenChart (E:=F) f hf x∈(fun e:OpenPartialHomeomorph Z E=>e.trans K) '' atlas E Z
  refine ⟨installedOpenChart (E:=E) f hf x,ad,?_⟩
  let _ : Nonempty Y:=⟨x⟩
  let e:=(hf.toOpenPartialHomeomorph f).symm
  change (e.trans (chartAt E x)).trans K=e.trans ((chartAt E x).trans K)
  exact OpenPartialHomeomorph.trans_assoc _ _ _

theorem original_installed_published_embedding_tangent_equiv
    [IsManifold (modelWithCornersSelf ℝ E) ∞ Y] [IsManifold (modelWithCornersSelf ℝ E) ∞ Z]
    (L:E≃L[ℝ]F) (f:Y→Z) (hf:IsOpenEmbedding f) (x:Y)
    (ad:installedOpenChart (E:=E) f hf x∈atlas E Z) :
    let _ : ChartedSpace F Y:=actualLinearReceivingChartedSpace L
    let _ : ChartedSpace F Z:=actualLinearReceivingChartedSpace L
    let I:=modelWithCornersSelf ℝ F
    let R:=(chartAt F x).symm∘installedOpenChart (E:=F) f hf x
    (ContMDiffAt I I ∞ f x)∧
    ∃J:F≃L[ℝ]F,J.toContinuousLinearMap=mfderiv I I f x∧
      J.symm.toContinuousLinearMap=mfderiv I I R (f x) := by
  let _ : ChartedSpace F Y:=actualLinearReceivingChartedSpace L
  let _ : ChartedSpace F Z:=actualLinearReceivingChartedSpace L
  let _ : IsManifold (modelWithCornersSelf ℝ F) ∞ Y :=
    actual_linear_receiving_atlas_has_same_smooth_transition L
  let _ : IsManifold (modelWithCornersSelf ℝ F) ∞ Z :=
    actual_linear_receiving_atlas_has_same_smooth_transition L
  have ad' := original_installed_open_chart_keeps_exact_linear_receiving_member L f hf x ad
  exact ⟨(original_installed_actual_smooth_inclusion_and_local_inverse f hf x ad').1,
    original_installed_actual_embedding_tangent_equivalence f hf x ad'⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_installed_open_chart_keeps_exact_linear_receiving_member
#print axioms EMClassification.ConverseGlue.original_installed_published_embedding_tangent_equiv
