import TOD2_CORNER_GNC_ACTUAL_SAME_PHYSICAL_AXIS_PRODUCES_OVERLAP_R2
import GEODESIC_ACTUAL_STATIONARY_ACCELERATION_R4

/-! The closed positive-side limit of the original isometry still
has nondegenerate pullback, so its actual axis differential is
onto. There is no extra transverse-full-rank premise at the edge. -/
namespace EMClassification.WedgeEdge
open Set Filter Function Matrix ClassificationInput
open scoped Matrix BigOperators Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
local notation "E" => SpaceTimeModel

theorem gnc_actual_nondegenerate_written_metric_detects_same_right_vector
    (G:Cov2) (x:E) (n:(G x).det≠0) (u v:E)
    (h:∀w:E,chartB G x w u=chartB G x w v) : u=v := by
  classical
  have C : IsUnit (G x) := (Matrix.isUnit_iff_isUnit_det (G x)).mpr (isUnit_iff_ne_zero.mpr n)
  have I := Matrix.mulVec_injective_iff_isUnit.mpr C
  have L (z:E) (i:Ix4) : chartB G x (eAxis i) z=(G x *ᵥ (fun j=>z j)) i := by
    rw [chartB_eval]
    simp [eAxis,Matrix.mulVec,dotProduct,ite_mul]
  have d : (G x *ᵥ (fun i=>u i))=G x *ᵥ (fun i=>v i) := by
    funext i
    exact (L u i).symm.trans ((h (eAxis i)).trans (L v i))
  exact PiLp.ext (congrFun (I d))

variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ActualCompletedTransverseRoom.closed_original_side_has_true_metric_and_onto
    {H:ClassificationInput (M:=M) (S:=S)} {G:Cov2} {O:Set E}
    (L:ActualCompletedTransverseRoom H G O) {x:E} (xO:x∈O) (xQ:x∈closure L.positive) :
    (∀u v,immersionMetric (coordTensor H.g L.p) L.f x u v=chartB G x u v)∧
    Surjective (fderiv ℝ L.f x) := by
  let F:=coordTensor H.g L.p
  let J:=fderiv ℝ L.f x
  have C:ContDiffAt ℝ (1+1) L.f x :=
    ((L.smooth x xO).contDiffAt (L.openO.mem_nhds xO)).of_le (by simp)
  have M : MetricConnectionAt F (L.f x) :=
    actualMetricConnectionAt H.g H.g_smooth H.lorentz L.p _ (L.intoSource xO)
  have Q := gnc_actual_closed_side_reads_same_open_metric_pair G F L.f L.positive
    x xQ C (L.lc x xO) M L.exactPull
  refine ⟨Q,?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=J.toLinearMap) rfl).mp
  intro u v A
  apply gnc_actual_nondegenerate_written_metric_detects_same_right_vector G x (L.reg x xO).2.1
  intro w
  rw [←Q w u,←Q w v]
  change chartB F (L.f x) (J w) (J u)=chartB F (L.f x) (J w) (J v)
  exact congrArg (fun z:E=>chartB F (L.f x) (J w) z) (show J u=J v from A)

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_nondegenerate_written_metric_detects_same_right_vector
#print axioms EMClassification.WedgeEdge.ActualCompletedTransverseRoom.closed_original_side_has_true_metric_and_onto
