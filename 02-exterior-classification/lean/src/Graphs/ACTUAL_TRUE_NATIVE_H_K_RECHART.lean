import TOD4_GRAPH_ACTUAL_TILTED_NATIVE_SHAPE_PRODUCER
import TOD4_GRAPH_ACTUAL_NORMAL_SAME_SECOND_FORM_RECHART
import TOD4_GRAPH_ACTUAL_NATIVE_JACOBI_SCALAR_COVARIANCE_R2

/-! A genuine reparametrization of the same graph pulls both
first and second forms through the same spatial Jacobian. The
coordinate acceleration correction cannot change the physical
shape potential used by the restricted Killing lapse. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_true_induced_h_K_read_same_spatial_rechart
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (F : SpaceModel→SpaceModel)
    (x : SpaceModel)
    (jC : ContDiffAt ℝ (1+1) j (F x)) (FC : ContDiffAt ℝ (1+1) F x)
    (near : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ F y ∧ DifferentiableAt ℝ j (F y))
    (orth : ∀ u,chartB G (j (F x)) (n (F x)) (fderiv ℝ j (F x) u)=0) :
    actualGraphImmersionNativeH G (j∘F) x=actualNativeSpatialMetricPull (actualGraphImmersionNativeH G j) F x ∧
    actualGraphImmersionNativeK G (j∘F) (n∘F) x=
      actualNativeSpatialMetricPull (actualGraphImmersionNativeK G j n) F x := by
  have d : fderiv ℝ (j∘F) x=(fderiv ℝ j (F x)).comp (fderiv ℝ F x) :=
    (HasFDerivAt.comp (f:=F) (g:=j) x near.self_of_nhds.2.hasFDerivAt
      near.self_of_nhds.1.hasFDerivAt).fderiv
  constructor
  · ext i k
    rw [actual_native_spatial_pull_reads_true_metric_pair]
    change immersionMetric G (j∘F) x (endUnitAxis i) (endUnitAxis k)=_
    rw [norm_cut_true_metric_all_slots G j (actualGraphImmersionNativeH G j)
      (F x) _ _ (fun _ _=>rfl)]
    unfold immersionMetric
    rw [d]
    rfl
  · ext i k
    rw [actual_native_spatial_pull_reads_true_metric_pair,
      actualGraph_immersion_same_shape_components]
    change -chartB G ((j∘F) x) ((n∘F) x) (immersionSecond G (j∘F) x (endUnitAxis i) (endUnitAxis k))=_
    exact actualGraph_true_same_second_fundamental_form_under_rechart G j n F x
      (endUnitAxis i) (endUnitAxis k) jC FC near orth

def actualGraphShapeSquare (h K : SpatialCov2) (x : SpaceModel) : ℝ :=
  let S := (h x)⁻¹*K x
  (S*S).trace

def actualGraphRestrictedKillingPotential
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (x : SpaceModel) : ℝ :=
  actualGraphShapeSquare (actualGraphImmersionNativeH G j) (actualGraphImmersionNativeK G j n) x+
    actualGraphSameNormalRicci G j n x

theorem actualGraph_same_physical_maximal_trace_and_Jacobi_potential_rechart
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (F : SpaceModel→SpaceModel)
    (x : SpaceModel)
    (jC : ContDiffAt ℝ (1+1) j (F x)) (FC : ContDiffAt ℝ (1+1) F x)
    (near : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ F y ∧ DifferentiableAt ℝ j (F y))
    (orth : ∀ u,chartB G (j (F x)) (n (F x)) (fderiv ℝ j (F x) u)=0)
    (h₀ : IsUnit (actualGraphImmersionNativeH G j (F x)).det)
    (j₀ : IsUnit (actualSpatialJacobian F x).det) :
    (((actualGraphImmersionNativeH G (j∘F) x)⁻¹)*
      actualGraphImmersionNativeK G (j∘F) (n∘F) x).trace=
      (((actualGraphImmersionNativeH G j (F x))⁻¹)*actualGraphImmersionNativeK G j n (F x)).trace ∧
    actualGraphRestrictedKillingPotential G (j∘F) (n∘F) x=
      actualGraphRestrictedKillingPotential G j n (F x) := by
  obtain ⟨h,K⟩ := actualGraph_true_induced_h_K_read_same_spatial_rechart G j n F x jC FC near orth
  obtain ⟨A,B⟩ := actualGraph_same_induced_shape_rechart_preserves_two_traces
    (actualGraphImmersionNativeH G j (F x)) (actualGraphImmersionNativeK G j n (F x))
    (actualSpatialJacobian F x) h₀ j₀
  refine ⟨?_,?_⟩
  · rw [h,K]
    exact A
  · unfold actualGraphRestrictedKillingPotential actualGraphShapeSquare
    rw [h,K]
    change _+actualGraphSameNormalRicci G j n (F x)=_+actualGraphSameNormalRicci G j n (F x)
    exact congrArg (fun r : ℝ=>r+actualGraphSameNormalRicci G j n (F x)) B

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_true_induced_h_K_read_same_spatial_rechart
#print axioms EMClassification.Tod4.actualGraph_same_physical_maximal_trace_and_Jacobi_potential_rechart