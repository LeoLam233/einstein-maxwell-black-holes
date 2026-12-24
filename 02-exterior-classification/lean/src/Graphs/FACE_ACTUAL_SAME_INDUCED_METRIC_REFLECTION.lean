import TOD4_GRAPH_FACE_ACTUAL_NULL_WEDGE_SMOOTH_FROM_RETURN_R7
import TOD4_GRAPH_ACTUAL_WRITTEN_INDUCED_METRIC_R2

/-! The doubled hypersurface uses the metric induced by the
same reflected ambient tensor. The odd physical height and
its actual tangent map intertwine the two face reflections. -/
namespace EMClassification.Tod4
open Set Filter Function Metric Matrix Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualFace_ambient_reflection_metric_all_slots
    (G : Cov2) (h : actualGraphFaceMetricPull G=G)
    (x u v : SpaceTimeModel) :
    chartB G (actualFaceReflectLinear x) (actualFaceReflectLinear u) (actualFaceReflectLinear v)=chartB G x u v := by
  conv_rhs => rw [←h]
  rw [chartB_eval,chartB_eval,actualFaceReflectLinear_reads_same x]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold actualGraphFaceMetricPull
  rw [actualFaceReflectLinear_slot,actualFaceReflectLinear_slot]
  ring

theorem actualFace_original_odd_graph_intertwines_reflection
    (w : SpaceModel→ℝ) (odd : ∀ x,w (actualGraphFaceReflect x)= -w x) :
    ∀ x,actualStationaryGraphWrittenInclusion w (actualGraphFaceReflect x)=
      actualFaceReflectLinear (actualStationaryGraphWrittenInclusion w x) := by
  intro x
  rw [actualFaceReflectLinear_reads_same]
  unfold actualStationaryGraphWrittenInclusion actualGraphSpacetimeFaceReflect
  rw [actualAxisRepack.apply_symm_apply,odd]

theorem actualFace_written_graph_inclusion_differentiable
    (w : SpaceModel→ℝ) (x : SpaceModel) (D : DifferentiableAt ℝ w x) :
    DifferentiableAt ℝ (actualStationaryGraphWrittenInclusion w) x :=
  actualAxisRepack.symm.differentiableAt.comp x (D.prodMk differentiableAt_id)

theorem actualFace_true_odd_graph_reflection_preserves_induced_metric
    (G : Cov2) (w : SpaceModel→ℝ)
    (iso : actualGraphFaceMetricPull G=G)
    (odd : ∀ x,w (actualGraphFaceReflect x)= -w x)
    (x : SpaceModel) (d : DifferentiableAt ℝ w x) (dr : DifferentiableAt ℝ w (actualGraphFaceReflect x)) :
    let h := actualStationaryGraphWrittenMetric G w
    ∀ i j,h x i j=actualGraphFaceSign i*actualGraphFaceSign j*h (actualGraphFaceReflect x) i j := by
  let J := actualStationaryGraphWrittenInclusion w
  let P := actualGraphFaceReflect.toLinearIsometry.toContinuousLinearMap
  intro h i j
  have H (u : SpaceModel) :
      fderiv ℝ J (P x) (P u)=actualFaceReflectLinear (fderiv ℝ J x u) := by
    have d0 : DifferentiableAt ℝ J x := actualFace_written_graph_inclusion_differentiable w x d
    have d1 : DifferentiableAt ℝ J (P x) := actualFace_written_graph_inclusion_differentiable w (P x) dr
    have lc := d1.hasFDerivAt.comp x P.hasFDerivAt
    have rc := actualFaceReflectLinear.hasFDerivAt.comp x d0.hasFDerivAt
    have e : (J∘P)=fun y=>actualFaceReflectLinear (J y) :=
      funext (actualFace_original_odd_graph_intertwines_reflection w odd)
    have D := (lc.congr_of_eventuallyEq (Eventually.of_forall (congrFun e.symm))).unique rc
    exact congrArg (fun c : SpaceModel→L[ℝ]SpaceTimeModel=>c u) D
  have a := actualFace_ambient_reflection_metric_all_slots G iso (J x)
    (fderiv ℝ J x (endUnitAxis i)) (fderiv ℝ J x (endUnitAxis j))
  rw [←H,←H,←actualFace_original_odd_graph_intertwines_reflection w odd x] at a
  change chartB G (J (actualGraphFaceReflect x)) (fderiv ℝ J (actualGraphFaceReflect x) (P (endUnitAxis i)))
    (fderiv ℝ J (actualGraphFaceReflect x) (P (endUnitAxis j)))=h x i j at a
  rw [show P (endUnitAxis i)=actualGraphFaceSign i • endUnitAxis i from actualGraphFaceReflect_axis i,
    show P (endUnitAxis j)=actualGraphFaceSign j • endUnitAxis j from actualGraphFaceReflect_axis j] at a
  simp only [map_smul,_root_.smul_apply,smul_eq_mul] at a
  rw [←a]
  change _=actualGraphFaceSign i*actualGraphFaceSign j*
    chartB G (J (actualGraphFaceReflect x))
      (fderiv ℝ J (actualGraphFaceReflect x) (endUnitAxis i))
      (fderiv ℝ J (actualGraphFaceReflect x) (endUnitAxis j))
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFace_ambient_reflection_metric_all_slots
#print axioms EMClassification.Tod4.actualFace_true_odd_graph_reflection_preserves_induced_metric
