import TOD2_NORM_ACTUAL_TAIL_KILLING_TWO_MATRIX_R8
import TOD2_NORM_ACTUAL_PHASE_AFFINE_TWIST_R3

/-! On the actual original stationary-product far chart,
the true physical metric is Lorentz, and the true generator
row g(T,·) is differentiable. These are produced from H,
not posited in the later normalized phase chart. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Manifold Topology ContDiff Matrix BigOperators
noncomputable section
set_option maxRecDepth 4650
set_option maxHeartbeats 4200000
local notation "V4" => SpaceTimeModel

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace V4 M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_original_product_metric_Killing_regular
    (H:ClassificationInput (M:=M) (S:=S)) :
    ∃R≥H.R,∀z:V4,R<‖(normOriginalTailFrame.symm z).2‖→
      DifferentiableAt ℝ (normNativeSourceTimeOne (H.normRealTailWrittenTensor H.g)) z ∧
      (Matrix.of (H.normRealTailWrittenTensor H.g z)).det<0 := by
  obtain ⟨R,hR,F⟩ := H.tailSpatial_floor
  refine ⟨R,hR,fun z hz=>?_⟩
  let p := H.tailSweep (normOriginalTailFrame.symm z)
  let P := H.normRealTailChart p
  let J := fluxTransferMatrix (fderiv ℝ P z)
  let V := writtenGenerator H.flow p
  let g := coordTensor H.g p
  let A : SectionCovector V4 := fun y=>chartB g y (V y)
  let g' : Cov2 := H.normRealTailWrittenTensor H.g
  have hp : H.tailSweep (normOriginalTailFrame.symm z)∈(extChartAt STModel p).source :=
    mem_extChartAt_source p
  have ht : P z∈(extChartAt STModel p).target := (extChartAt STModel p).map_source hp
  have jp := H.norm_real_tailChart_matrix_nonsingular p z (hR.trans_lt hz) (F _ hz) hp
  have gd := actualWritten_lorentz_det_negative H.g H.lorentz p ht
  have gJ : g' z=Jᵀ*g (P z)*J :=
    H.norm_real_tailChart_matrix_pull H.g H.metric_stationary p z (hR.trans_lt hz) hp
  have G : (g' z).det<0 := by
    rw [gJ,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    change J.det*(g (P z)).det*J.det<0
    rw [show J.det*(g (P z)).det*J.det=(g (P z)).det*(J.det)^2 by ring]
    exact mul_neg_of_neg_of_pos gd (sq_pos_of_ne_zero jp)
  have neighborhood := H.norm_actual_tail_chart_source_germ p z R hR hz hp
  have e : normNativeSourceTimeOne g'=ᶠ[𝓝 z] sectionPullOne P A := by
    filter_upwards [neighborhood] with y hy
    have hx := hR.trans_lt hy.1
    exact norm_chart_time_contraction_from_actual_matrix P V g' g y
      (H.norm_real_tailChart_generator_exact p y hx hy.2)
      (H.norm_real_tailChart_matrix_pull H.g H.metric_stationary p y hx hy.2)
  have d : DifferentiableAt ℝ A (P z) :=
    (H.norm_ambient_KillingTwo_is_actual_chart_lower_exterior p (P z) 0 0 ht).1
  have r : ContDiffAt ℝ 2 P z :=
    (H.norm_real_tailChart_CTop p z (hR.trans_lt hz) hp).of_le (by simp)
  have PD := (r.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have T : DifferentiableAt ℝ (sectionPullOne P A) z :=
    (d.comp z (r.differentiableAt (by decide))).clm_comp PD
  exact ⟨T.congr_of_eventuallyEq e,G⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_original_product_metric_Killing_regular
