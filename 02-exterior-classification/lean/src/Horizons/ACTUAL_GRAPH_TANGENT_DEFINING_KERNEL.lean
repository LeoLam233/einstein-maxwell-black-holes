import TOD6_HORIZON_ACTUAL_GRAPH_DEFINING_TEST_FLUX_R2
import NULL_AREA_REGULAR_PHYSICAL_COVECTOR_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem horizon_written_graph_tangent_iff_defining_kernel
    (b : SpaceModel → ℝ) {x : SpaceModel} (hb : DifferentiableAt ℝ b x) :
    let J := fluxBoxFrame 1 (by norm_num)
    let X := fun y : SpaceModel => J (b y,y)
    let r := horizonActualGraphDefining b
    ∀ w : SpaceTimeModel,
      (∃ a : SpaceModel, fderiv ℝ X x a = w) ↔ fderiv ℝ r (X x) w = 0 := by
  dsimp only
  intro w
  let J := fluxBoxFrame 1 (by norm_num)
  let X := fun y : SpaceModel => J (b y,y)
  let r := horizonActualGraphDefining b
  let db := fderiv ℝ b x
  have hX : HasFDerivAt X (J.toContinuousLinearMap.comp
      (db.prod (ContinuousLinearMap.id ℝ SpaceModel))) x :=
    J.hasFDerivAt.comp x (hb.hasFDerivAt.prodMk (hasFDerivAt_id x))
  have hD (a : SpaceModel) : fderiv ℝ X x a = J (db a,a) := by rw [hX.fderiv]; rfl
  have hr := (horizon_actual_graph_defining_fderiv b x hb).2.fderiv
  have hR (v : SpaceTimeModel) : fderiv ℝ r (X x) v = v 0 - db (nullAreaGraphProjection v) := by
    rw [hr]
    rfl
  constructor
  · rintro ⟨a,rfl⟩
    rw [hR,hD,(nullArea_fluxBoxFrame_one_coords (db a) a).1,
      (nullArea_fluxBoxFrame_one_coords (db a) a).2,sub_self]
  · intro hw
    refine ⟨nullAreaGraphProjection w,?_⟩
    rw [hD,← sub_eq_zero.mp ((hR w).symm.trans hw)]
    exact nullAreaSpaceTime_vertical_base w

end
end EMClassification
#print axioms EMClassification.horizon_written_graph_tangent_iff_defining_kernel
