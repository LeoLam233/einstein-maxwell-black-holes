import TOD4_GRAPH_ACTUAL_REST_CARTESIAN_TRUE_MATRIX_PRODUCTS_GRADED_WORDS_R4
import integration_tod3.RestActualTwistCriticalAssembly

open Set Filter Function Metric Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
namespace EMClassification.Tod4
open EMClassification.Tod3.RestHarmonic
noncomputable section

theorem actualOuter_same_rest_time_cut_has_true_smooth_affine_inclusion (t : ℝ) :
    ContDiff ℝ ∞ (restTimeWrittenSlice t) := by
  exact contDiff_const.add restSpatialToSpaceTime.contDiff

theorem actualOuter_same_harmonic_native_slot_derivative_restricts_to_true_cut
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {t R : ℝ}
    (tail : ∀ x : SpaceModel,R<‖x‖ → restTimeWrittenSlice t x∈V) (w : SpaceTimeModel→ℝ)
    (W : ContDiffOn ℝ ∞ w V) (a : Ix4) :
    ContDiffOn ℝ ∞ (fun x=>chartPartial w (restTimeWrittenSlice t x) a) (restActualExteriorOpen R) := by
  have SC : ContDiffOn ℝ ∞ (fun x=>chartPartial w x a) V :=
    (W.fderiv_of_isOpen C.isOpen (by simp)).clm_apply contDiffOn_const
  exact SC.comp (actualOuter_same_rest_time_cut_has_true_smooth_affine_inclusion t).contDiffOn (fun _ X=>tail _ X)

theorem actualOuter_same_harmonic_chart_metric_inverse_curl_and_density_are_native_smooth
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {t R : ℝ}
    (tail : ∀ x : SpaceModel,R<‖x‖ → restTimeWrittenSlice t x∈V) :
    let g := fun x=>C.metric (restTimeWrittenSlice t x)
    let q := fun x=>(g x)⁻¹
    let b := fun x=>restWrittenTimeExterior C.metric (restTimeWrittenSlice t x)
    let ρ := fun x=>Real.sqrt (-(g x).det)
    actualOuterSameWrittenMatrixSmooth g R ∧ actualOuterSameWrittenMatrixSmooth q R ∧
    actualOuterSameWrittenMatrixSmooth b R ∧ ContDiffOn ℝ ∞ ρ (restActualExteriorOpen R) := by
  intro g q b ρ
  let O := restActualExteriorOpen R
  have s := (actualOuter_same_rest_time_cut_has_true_smooth_affine_inclusion t).contDiffOn (s:=O)
  have GS : actualOuterSameWrittenMatrixSmooth g R := fun i j=>
    (C.metricSmooth i j).comp s (fun x X=>tail x X)
  have QS : actualOuterSameWrittenMatrixSmooth q R := fun i j=>
    actualMatrix_inverse_coefficient_contDiffOn O g GS (fun x X=>(C.negativeDet _ (tail x X)).ne) i j
  have BS : actualOuterSameWrittenMatrixSmooth b R := by
    intro i j
    exact (actualOuter_same_harmonic_native_slot_derivative_restricts_to_true_cut (C:=C) tail
      (fun z=>C.metric z 0 j) (C.metricSmooth 0 j) i).sub
      (actualOuter_same_harmonic_native_slot_derivative_restricts_to_true_cut (C:=C) tail
        (fun z=>C.metric z 0 i) (C.metricSmooth 0 i) j)
  have PS : ContDiffOn ℝ ∞ ρ O :=
    (actualMatrix_det_contDiffOn O g GS).neg.sqrt (fun x X=>neg_ne_zero.mpr (C.negativeDet _ (tail x X)).ne)
  exact ⟨GS,QS,BS,PS⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_harmonic_native_slot_derivative_restricts_to_true_cut
#print axioms EMClassification.Tod4.actualOuter_same_harmonic_chart_metric_inverse_curl_and_density_are_native_smooth

