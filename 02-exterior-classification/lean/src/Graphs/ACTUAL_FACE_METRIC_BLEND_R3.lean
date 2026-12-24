import TOD4_GRAPH_ACTUAL_ANGULAR_FACE_SWITCH_R3

/-! The actual metric blend before the flatness argument:
it is invariant under the spacetime face reflection, and
equals the original written metric on the closed exterior
wedge including the zero normal section. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphFaceMetricSign (i : Ix4) : ℝ :=
  Fin.cases (-1) actualGraphFaceSign i

theorem actualGraphFaceMetricSign_sq (i : Ix4) :
    actualGraphFaceMetricSign i*actualGraphFaceMetricSign i=1 := by
  refine Fin.cases ?_ (fun j=>?_ ) i
  · norm_num [actualGraphFaceMetricSign]
  · exact actualGraphFaceReflect_sq j

def actualGraphFaceMetricPull (G : Cov2) (x : SpaceTimeModel) : Matrix Ix4 Ix4 ℝ :=
  fun i j=>actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*
    G (actualGraphSpacetimeFaceReflect x) i j

def actualGraphFaceBlendedMetric (G : Cov2) (x : SpaceTimeModel) : Matrix Ix4 Ix4 ℝ :=
  fun i j=>actualGraphFaceAngularSwitch x*G x i j+
    (1-actualGraphFaceAngularSwitch x)*actualGraphFaceMetricPull G x i j

theorem actualGraphFaceMetricPull_involutive (G : Cov2) :
    actualGraphFaceMetricPull (actualGraphFaceMetricPull G)=G := by
  funext x
  ext i j
  unfold actualGraphFaceMetricPull
  rw [actualGraphSpacetimeFaceReflect_involutive x]
  calc
    _ = (actualGraphFaceMetricSign i*actualGraphFaceMetricSign i)*
        (actualGraphFaceMetricSign j*actualGraphFaceMetricSign j)*G x i j := by ring
    _ = _ := by rw [actualGraphFaceMetricSign_sq,actualGraphFaceMetricSign_sq,one_mul,one_mul]

theorem actualGraphFaceBlendedMetric_is_reflection_invariant (G : Cov2) :
    actualGraphFaceMetricPull (actualGraphFaceBlendedMetric G)=actualGraphFaceBlendedMetric G := by
  funext x
  ext i j
  have f := congrArg (fun H : Cov2=>H x i j) (actualGraphFaceMetricPull_involutive G)
  change actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*
    actualGraphFaceMetricPull G (actualGraphSpacetimeFaceReflect x) i j=G x i j at f
  unfold actualGraphFaceBlendedMetric
  change actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*
    (actualGraphFaceAngularSwitch (actualGraphSpacetimeFaceReflect x)*G (actualGraphSpacetimeFaceReflect x) i j+
      (1-actualGraphFaceAngularSwitch (actualGraphSpacetimeFaceReflect x))*
        actualGraphFaceMetricPull G (actualGraphSpacetimeFaceReflect x) i j)=_
  rw [actualGraphFaceAngular_switch_flip]
  calc
    _ = (1-actualGraphFaceAngularSwitch x)*actualGraphFaceMetricPull G x i j+
      actualGraphFaceAngularSwitch x*(actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*
        actualGraphFaceMetricPull G (actualGraphSpacetimeFaceReflect x) i j) := by
      unfold actualGraphFaceMetricPull
      ring
    _ = _ := by rw [f,add_comm]

theorem actualGraphFaceBlendedMetric_same_outer_wedge
    (G : Cov2) (x : SpaceTimeModel) (h : |x 0|≤x 1)
    (axis : actualGraphNormalRadius x=0→actualGraphFaceMetricPull G x=G x) :
    actualGraphFaceBlendedMetric G x=G x := by
  ext i j
  have p : 0≤actualGraphNormalRadius x := Real.sqrt_nonneg _
  rcases lt_or_eq_of_le p with hpos|hzero
  · have d := actualGraphFaceAngular_switch_is_one_on_outer_wedge x h hpos
    unfold actualGraphFaceBlendedMetric
    rw [d,one_mul,sub_self,zero_mul,add_zero]
  · have E := congrArg (fun m : Matrix Ix4 Ix4 ℝ=>m i j) (axis hzero.symm)
    unfold actualGraphFaceBlendedMetric
    rw [E]
    ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphFaceMetricSign_sq
#print axioms EMClassification.Tod4.actualGraphFaceMetricPull_involutive
#print axioms EMClassification.Tod4.actualGraphFaceBlendedMetric_is_reflection_invariant
#print axioms EMClassification.Tod4.actualGraphFaceBlendedMetric_same_outer_wedge
