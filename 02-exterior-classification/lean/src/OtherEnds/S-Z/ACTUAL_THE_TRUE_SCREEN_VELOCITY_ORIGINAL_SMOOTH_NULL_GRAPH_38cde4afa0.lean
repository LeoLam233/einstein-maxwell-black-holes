import TOD6_HORIZON_ACTUAL_GRAPH_TANGENT_DEFINING_KERNEL
import NULL_AREA_REGULAR_PHYSICAL_COVECTOR_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The tangent lift uses the actual three written components, not a choice
of a preimage; hence it is continuous for a continuous moving physical frame. -/
theorem other_end_actual_written_null_sheet_tangent_reconstructs_from_its_spatial_components
    (b : SpaceModel → ℝ) {x : SpaceModel} (hb : DifferentiableAt ℝ b x)
    (w:SpaceTimeModel) :
    let J := fluxBoxFrame 1 (by norm_num)
    let X := fun y:SpaceModel => J (b y,y)
    fderiv ℝ (horizonActualGraphDefining b) (X x) w=0 →
      fderiv ℝ X x (nullAreaGraphProjection w)=w := by
  dsimp only
  intro hw
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun y:SpaceModel => J (b y,y)
  let db := fderiv ℝ b x
  have hX : HasFDerivAt X
      (J.toContinuousLinearMap.comp (db.prod (ContinuousLinearMap.id ℝ SpaceModel))) x :=
    J.hasFDerivAt.comp x (hb.hasFDerivAt.prodMk (hasFDerivAt_id x))
  obtain ⟨a,ha⟩ := (horizon_written_graph_tangent_iff_defining_kernel b hb w).mpr hw
  have he : fderiv ℝ X x a=J (db a,a) := by rw [hX.fderiv]; rfl
  have hπ : nullAreaGraphProjection w=a := by
    rw [←ha,he]
    exact (nullArea_fluxBoxFrame_one_coords (db a) a).2
  rw [hπ]
  exact ha
end
end EMClassification
#print axioms EMClassification.other_end_actual_written_null_sheet_tangent_reconstructs_from_its_spatial_components
