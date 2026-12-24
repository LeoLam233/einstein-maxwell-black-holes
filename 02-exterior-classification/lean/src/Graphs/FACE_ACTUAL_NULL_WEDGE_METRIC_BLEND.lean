import TOD4_GRAPH_FACE_ACTUAL_NULL_WEDGE_ANGULAR_SWITCH
import TOD4_GRAPH_FACE_ACTUAL_REFLECTED_METRIC_FLAT_JETS_R5

/-! The actual reflected metric in the true null eigenchart.
In its exterior positive quadrant the original written metric is
unchanged, and the reflection is an exact isometry of the whole
extension. Smoothness uses the physical zero-jet defect separately. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

def actualFaceNullBlendedMetric (G : Cov2) (x : SpaceTimeModel) : Matrix Ix4 Ix4 ℝ :=
  fun i j=>actualGraphFaceMetricPull G x i j+
    actualFaceNullAngularSwitch x*(G x i j-actualGraphFaceMetricPull G x i j)

theorem actualFaceNullBlendedMetric_invariant (G : Cov2) :
    actualGraphFaceMetricPull (actualFaceNullBlendedMetric G)=actualFaceNullBlendedMetric G := by
  funext x
  ext i j
  have f := congrArg (fun H : Cov2=>H x i j) (actualGraphFaceMetricPull_involutive G)
  change actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*
    actualGraphFaceMetricPull G (actualGraphSpacetimeFaceReflect x) i j=G x i j at f
  unfold actualFaceNullBlendedMetric
  change actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*
    (actualGraphFaceMetricPull G (actualGraphSpacetimeFaceReflect x) i j+
      actualFaceNullAngularSwitch (actualGraphSpacetimeFaceReflect x)*
        (G (actualGraphSpacetimeFaceReflect x) i j-actualGraphFaceMetricPull G (actualGraphSpacetimeFaceReflect x) i j))=_
  rw [actualFaceNullAngularSwitch_flip]
  calc
    _ = (actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*
      actualGraphFaceMetricPull G (actualGraphSpacetimeFaceReflect x) i j)+
      (1-actualFaceNullAngularSwitch x)*
      (actualGraphFaceMetricPull G x i j-actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*
        actualGraphFaceMetricPull G (actualGraphSpacetimeFaceReflect x) i j) := by
      unfold actualGraphFaceMetricPull
      ring
    _ = _ := by rw [f]; ring

theorem actualFaceNullBlendedMetric_same_closed_wedge (G : Cov2) (x : SpaceTimeModel)
    (a : 0≤x 0) (b : 0≤x 1)
    (same : actualGraphNormalRadius x=0→actualGraphFaceMetricPull G x=G x) :
    actualFaceNullBlendedMetric G x=G x := by
  ext i j
  by_cases r : actualGraphNormalRadius x=0
  · have E := congrArg (fun m : Matrix Ix4 Ix4 ℝ=>m i j) (same r)
    unfold actualFaceNullBlendedMetric
    rw [E,sub_self,mul_zero,add_zero]
  · have s : 0<actualGraphNormalRadius x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm r)
    unfold actualFaceNullBlendedMetric
    rw [actualFaceNullAngularSwitch_outer_one x a b s,one_mul]
    ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFaceNullBlendedMetric_invariant
#print axioms EMClassification.Tod4.actualFaceNullBlendedMetric_same_closed_wedge
