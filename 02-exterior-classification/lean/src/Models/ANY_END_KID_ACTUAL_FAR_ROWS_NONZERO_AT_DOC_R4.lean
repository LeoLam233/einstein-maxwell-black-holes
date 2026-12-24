import TOD2_ANY_END_KID_09_R2
import TOD2_ANY_END_KID_ACTUAL_T_NONZERO_IN_ORIGINAL_DOC_R2
import TOD2_NORM_ORIGINAL_INVERSE_ASYMPTOTIC_FRAME

/-! Lower components on the arbitrary physical end reconstruct the
same original Killing vector. Their simultaneous vanishing would be
a true fixed point in DOC, not a coordinate zero. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace F M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem OriginalKIDEndContext.actual_far_Killing_rows_nonzero_at_own_DOC
    (Q:OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R≥Q.R,∀x:E,R<‖x‖→Q.selectedEnd.ι x∈Q.raw.outside→
      Q.normOriginalGlobalKillingRows x≠0 := by
  obtain ⟨R,R0,Supply⟩:=Q.norm_original_far_selected_chart_supply
  refine ⟨R,(le_max_left _ _).trans R0,fun x X doc zero=>?_⟩
  let p:=Q.selectedEnd.ι x
  let O:=anyEnd_normEndTailGerm Q p R
  let j:=Q.endMap p
  let N:=Q.normOriginalEndNormalWritten p
  let G:=coordTensor Q.raw.g p
  let V:=normWrittenFlowV (Q.raw.normWrittenOriginalFlow p)
  let W:=V (j x)
  obtain ⟨ho,XO,FAR,DOM,INV,_⟩:=Supply x X
  have hp := DOM x XO
  have hx := FAR x XO
  have hz : j x∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  let M₁:=actualMetricConnectionAt Q.raw.g Q.raw.g_smooth Q.raw.lorentz p (j x) hz
  let geom := Q.norm_original_cut_geometry_actual_germ p O ho FAR DOM INV x XO
  have row (a:Ix4) : normCutKillingComponent G j N V x a=0 :=
    (Q.norm_original_GlobalKilling_written_exact p x hx hp a).symm.trans (congrFun zero a)
  have n0 : chartB G (j x) W (N x)=0 := row 0
  have s0 (i:Ix3) : chartB G (j x) W (fderiv ℝ j x (endUnitAxis i))=0 := row i.succ
  have c0 (a:Ix4) : normTrueFrameUpper G j Q.endMetric x (N x) W a=0 := by
    refine Fin.cases ?_ (fun i=>?_) a
    · change -chartB G (j x) W (N x)=0
      rw [n0,neg_zero]
    · change normCutRaisedTangential G j Q.endMetric x W i=0
      unfold normCutRaisedTangential
      change ((Q.endMetric x)⁻¹ *ᵥ fun i=>chartB G (j x) W (fderiv ℝ j x (endUnitAxis i))) i=0
      have T : (fun i:Ix3=>chartB G (j x) W (fderiv ℝ j x (endUnitAxis i)))=0 := funext s0
      rw [T,Matrix.mulVec_zero]
      rfl
  have E1 := norm_original_upper_components_expand_same_vector G j Q.endMetric x (N x) W
    M₁ geom.normal.self_of_nhds geom.orthogonal.self_of_nhds geom.spatial (INV x XO)
  have W0 : W=0 := E1.trans (by simp only [c0,zero_smul,Finset.sum_const_zero])
  have read : W=chartForward p p (Q.raw.T p) := by
    change normWrittenFlowV (Q.raw.normWrittenOriginalFlow p) (j x)=_
    rw [Q.raw.norm_original_generator_is_same_T p hz]
    have J : j x=extChartAt STModel p p := rfl
    rw [J,(extChartAt STModel p).left_inv (mem_extChartAt_source p)]
  have Z : Q.raw.T p=0 := by
    have E2 := chartBackward_forward p p hp (Q.raw.T p)
    rw [←read,W0,map_zero] at E2
    exact E2.symm
  exact (Q.raw.actual_original_T_ne_zero_at_own_DOC ⟨p,doc⟩) Z

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.actual_far_Killing_rows_nonzero_at_own_DOC
