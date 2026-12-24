import TOD4_S1_ACTUAL_ROUGH_CURVE_TRUE_AUXILIARY_SPEED_RECHART

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The same actual native inward motion solves the same
physical vector field in every receiving chart. Its derivative
is transported by the true ambient rechart; no coordinate
vector equality across charts is inferred. -/
theorem ClassificationInput.actualS1_same_native_inward_motion_derivative_is_covariant_in_every_receiving_chart
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (z : ℝ→SpaceTimeModel) (t : ℝ)
    (Z : z t∈(extChartAt STModel p).target)
    (v : TVec ((extChartAt STModel p).symm (z t)))
    (D : HasDerivAt z (chartForward p ((extChartAt STModel p).symm (z t)) v) t) :
    let f := (extChartAt STModel p).symm∘z
    ContinuousAt f t ∧ ∀ q : M,f t∈(extChartAt STModel q).source→
      HasDerivAt ((extChartAt STModel q)∘f) (chartForward q (f t) v) t := by
  intro f
  let e := extChartAt STModel p
  have FC : ContinuousAt f t :=
    ((continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds Z)).comp D.continuousAt
  refine ⟨FC,fun q Q=>?_⟩
  have A : HasDerivAt (e∘f) (chartForward p (f t) v) t := by
    apply D.congr_of_eventuallyEq
    filter_upwards [D.continuousAt.tendsto.eventually ((isOpen_extChartAt_target p).eventually_mem Z)] with y Y
    exact e.right_inv Y
  have P : f t∈e.source := e.map_target Z
  obtain ⟨B,_⟩ := H.actualS1_same_rough_physical_curve_aux_speed_rechart H.timeDirection p q f t FC P Q A.differentiableAt
  rw [A.deriv,Function.comp_apply,H.rechart_deriv P Q v] at B
  exact B

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_same_native_inward_motion_derivative_is_covariant_in_every_receiving_chart
