import TOD6_HORIZON_ACTUAL_AUX_NULL_METRIC_PHYSICAL_RECHART
import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_CHART_OVERLAP_SMOOTH

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The genuine speed of one locally Lipschitz physical curve, on the
points where its actual chart derivative exists, uses the same auxiliary
density in any two original overlapping charts. A different chart cannot
introduce a second arclength clock. -/
theorem ClassificationInput.actualS1_same_rough_physical_curve_aux_speed_rechart
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x)
    (p q : M) (b : ℝ→M) (t : ℝ) (bt : ContinuousAt b t)
    (P : b t∈(extChartAt STModel p).source) (Q : b t∈(extChartAt STModel q).source)
    (bp : DifferentiableAt ℝ ((extChartAt STModel p)∘b) t) :
    let e := (extChartAt STModel p)∘b
    let f := (extChartAt STModel q)∘b
    HasDerivAt f (fderiv ℝ (H.rechart p q) (e t) (deriv e t)) t ∧
      Real.sqrt (H.originalAuxiliaryNullMetric V q (f t) (deriv f t) (deriv f t))=
      Real.sqrt (H.originalAuxiliaryNullMetric V p (e t) (deriv e t) (deriv e t)) := by
  intro e f
  let E := extChartAt STModel p
  have target : e t∈E.target := E.map_source P
  have src : E.symm (e t)∈(extChartAt STModel q).source := by
    change E.symm (E (b t))∈_
    rwa [E.left_inv P]
  have J := (H.actual_rechart_smooth_on_original_overlap p q target src).differentiableAt (by simp)
  have D := J.hasFDerivAt.comp_hasDerivAt t bp.hasDerivAt
  have near : ∀ᶠ s in 𝓝 t,b s∈E.source :=
    bt.eventually ((isOpen_extChartAt_source p).mem_nhds P)
  have same : f=ᶠ[𝓝 t] (H.rechart p q)∘e := by
    filter_upwards [near] with s S
    exact (H.rechart_val S q).symm
  have Df : HasDerivAt f (fderiv ℝ (H.rechart p q) (e t) (deriv e t)) t :=
    D.congr_of_eventuallyEq same
  refine ⟨Df,?_⟩
  have E0 : f t=H.rechart p q (e t) := same.eq_of_nhds
  rw [Df.deriv,E0]
  exact congrArg Real.sqrt (H.original_auxiliary_null_metric_rechart V p q (b t) P Q (deriv e t) (deriv e t))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_rough_physical_curve_aux_speed_rechart
