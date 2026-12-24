import TOD6_OTHER_END_ACTUAL_THE_SAME_GENUINE_ORDINARY_HORIZON_ROOM_PAYS_RADICAL_RECURRENCE_AND_RADIAL_JACOBI_CURVATURE_FOR_THE_ACTUAL_METRIC_R3
import TOD6_HORIZON_PHYSICAL_AFFINE_CONNECTION_COVARIANT_R5
open Set Filter Function MeasureTheory Metric
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 2000000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
/-- Differentiate containment in the real graph along a screen
coordinate. The transported normal need not be separately assumed
orthogonal to the spatial derivative. -/
theorem other_end_actual_derivative_of_a_disk_germ_contained_in_the_true_graph_annihilates_the_parallel_radical
    {Q:Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (G:Cov2) (X:SpaceModel→SpaceTimeModel) (P:SpaceTimeModel→L[ℝ]SpaceModel)
    (J:Q→SpaceTimeModel) (x:Q) (k K:SpaceTimeModel)
    (hJ:DifferentiableAt ℝ J x) (hX:DifferentiableAt ℝ X (P (J x)))
    (hSheet:∀ᶠ y in 𝓝 x,J y=X (P (J y)))
    (hRad:∀ w,chartB G (J x) k w=0 ↔ ∃ v,fderiv ℝ X (P (J x)) v=w)
    (hK:∃ a:ℝ,K=a • k) :
    ∀ v:Q,chartB G (J x) K (fderiv ℝ J x v)=0 := by
  have hp : HasFDerivAt (fun y:Q => P (J y)) (P.comp (fderiv ℝ J x)) x :=
    P.hasFDerivAt.comp x hJ.hasFDerivAt
  have h : HasFDerivAt J ((fderiv ℝ X (P (J x))).comp (P.comp (fderiv ℝ J x))) x :=
    (hX.hasFDerivAt.comp x hp).congr_of_eventuallyEq hSheet
  obtain ⟨a,ha⟩:=hK
  intro v
  have hv : chartB G (J x) k (fderiv ℝ J x v)=0 := (hRad _).mpr
    ⟨P (fderiv ℝ J x v),congrArg (fun D:Q→L[ℝ]SpaceTimeModel => D v) h.fderiv.symm⟩
  rw [ha,map_smul,smul_apply,smul_eq_mul,hv,mul_zero]

/-- Pull the pairing from this normalized affine box to native physical
vectors at the actual terminal event of the first disk. -/
theorem ClassificationInput.other_end_actual_original_physical_scalar_pairing_of_two_native_vectors_equals_the_normalized_affine_reading
    (H:ClassificationInput (M:=M) (S:=S)) (p q:M) (hq:q∈(extChartAt STModel p).source)
    (o:SpaceTimeModel) (L:SpaceTimeModel≃L[ℝ]SpaceTimeModel) (u v:TVec q) :
    let e:=extChartAt STModel p
    let G:=nullFluxBoxMetric (coordTensor H.g p) o L
    let x:=L.symm (e q-o)
    H.g q u v=chartB G x (L.symm (chartForward p q u)) (L.symm (chartForward p q v)) := by
  dsimp only
  rw [nullFluxBoxMetric_bilinear,L.apply_symm_apply,L.apply_symm_apply,L.apply_symm_apply,
    add_comm o,sub_add_cancel,chartB_read_at_source H.g p q hq,
    chartBackward_forward p q hq u,chartBackward_forward p q hq v]

end
end EMClassification
#print axioms EMClassification.other_end_actual_derivative_of_a_disk_germ_contained_in_the_true_graph_annihilates_the_parallel_radical
#print axioms EMClassification.ClassificationInput.other_end_actual_original_physical_scalar_pairing_of_two_native_vectors_equals_the_normalized_affine_reading
