import TOD4_GRAPH_FACE_ACTUAL_NULL_WEDGE_METRIC_BLEND
import TOD4_GRAPH_FACE_ACTUAL_GENERAL_FLAT_SMOOTH_R5

/-! In the true null eigenchart the same normalized metric is
extended smoothly across a complete local bifurcation axis.
Pointwise germ invariance of the original metric suffices, and
the exterior restriction retains the very same written tensor. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace Matrix
open scoped Topology ContDiff BigOperators
noncomputable section

def actualFaceReflectLinear : SpaceTimeModel→L[ℝ]SpaceTimeModel :=
  ContinuousLinearMap.id ℝ SpaceTimeModel-(2:ℝ) • actualFaceNormalProjection

theorem actualFaceReflectLinear_slot (x : SpaceTimeModel) (i : Ix4) :
    actualFaceReflectLinear x i=actualGraphFaceMetricSign i*x i := by
  unfold actualFaceReflectLinear
  rw [_root_.sub_apply,_root_.smul_apply]
  change x i-2*actualFaceNormalProjection x i=_
  rw [actualFaceNormalProjection_read]
  fin_cases i
  · change x 0-2*x 0=(-1)*x 0
    ring
  · change x 1-2*x 1=(-1)*x 1
    ring
  · change x 2-2*0=1*x 2
    ring
  · change x 3-2*0=1*x 3
    ring

theorem actualFaceReflectLinear_reads_same (x : SpaceTimeModel) :
    actualFaceReflectLinear x=actualGraphSpacetimeFaceReflect x := by
  apply PiLp.ext
  intro i
  rw [actualFaceReflectLinear_slot]
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [actualGraphSpacetimeFaceReflect_x0]
    change (-1)*x 0= -x 0
    ring
  · change actualGraphFaceSign j*x j.succ=
      actualGraphFaceReflect ((Tod3.ChartCovariance.actualAxisRepack x).2) j
    rw [actualGraphFaceReflect_slot]
    rfl

theorem actualFaceReflectLinear_axis (i : Ix4) :
    actualFaceReflectLinear (actualFaceAmbientAxis i)=actualGraphFaceMetricSign i • actualFaceAmbientAxis i := by
  apply PiLp.ext
  intro j
  rw [actualFaceReflectLinear_slot]
  change actualGraphFaceMetricSign j*actualFaceAmbientAxis i j=
    actualGraphFaceMetricSign i*actualFaceAmbientAxis i j
  by_cases eq : j=i
  · rw [eq]
  · rw [actualFaceAmbientAxis_read,ite_eq_right eq,mul_zero,mul_zero]

theorem actualFaceReflectLinear_fixes_axis (x : SpaceTimeModel)
    (hx : actualGraphNormalRadius x=0) : actualFaceReflectLinear x=x := by
  have Z : actualFaceNormalProjection x=0 := norm_eq_zero.mp
    ((actualFaceNormalProjection_norm x).trans hx)
  unfold actualFaceReflectLinear
  rw [_root_.sub_apply,_root_.smul_apply]
  change x-(2:ℝ) • actualFaceNormalProjection x=x
  rw [Z,smul_zero,sub_zero]

set_option maxHeartbeats 1800000 in
theorem actualFace_same_null_wedge_smooth_reflection_from_return
    (G : Cov2) (O : Opens SpaceTimeModel) (p : SpaceTimeModel) (R scale : ℝ)
    (hp : actualGraphNormalRadius p=0) (ko : closedBall p R⊆O)
    (GT : ∀ i j,ContDiffOn ℝ ∞ (fun x=>G x i j) O)
    (JO : MapsTo actualFaceReflectLinear O O) (hs : 1<scale)
    (A : SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (axes : ∀ i,A (actualFaceAmbientAxis i)=actualFaceBoostScalar scale i • actualFaceAmbientAxis i)
    (fixed : ∀ x∈closedBall p R,actualGraphNormalRadius x=0→A x=x)
    (original : ∀ x∈closedBall p R,actualGraphNormalRadius x=0→
      ∀ i j,(fun y=>G y i j)=ᶠ[𝓝 x]
        (fun y=>actualFaceBoostScalar scale i*actualFaceBoostScalar scale j*G (A y) i j)) :
    (∀ i j, ContDiffOn ℝ ∞ (fun x=>actualFaceNullBlendedMetric G x i j) (ball p R)) ∧
    actualGraphFaceMetricPull (actualFaceNullBlendedMetric G)=actualFaceNullBlendedMetric G ∧
    (∀ x∈closedBall p R,0≤x 0→0≤x 1→actualFaceNullBlendedMetric G x=G x) := by
  have H (i j : Ix4) : ContDiffOn ℝ ∞ (fun x=>actualGraphFaceMetricPull G x i j) O := by
    have C : ContDiffOn ℝ ∞ (fun _ : SpaceTimeModel=>actualGraphFaceMetricSign i*actualGraphFaceMetricSign j) O :=
      contDiffOn_const
    have P := C.mul ((GT i j).comp actualFaceReflectLinear.contDiff.contDiffOn JO)
    apply P.congr
    intro x _
    change actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*G (actualGraphSpacetimeFaceReflect x) i j=_
    rw [←actualFaceReflectLinear_reads_same]
    rfl
  have Z (x : SpaceTimeModel) (hx : x∈closedBall p R) (z : actualGraphNormalRadius x=0)
      (i j : Ix4) (I : List Ix4) :
      actualFaceAxisWord actualFaceAmbientAxis I
        (fun y=>G y i j-actualGraphFaceMetricPull G y i j) x=0 := by
    have q := actualFace_same_metric_reflection_defect_flat actualFaceAmbientAxis scale hs
      A actualFaceReflectLinear axes actualFaceReflectLinear_axis O x (ko hx) (fixed x hx z)
      (actualFaceReflectLinear_fixes_axis x z) JO G GT (original x hx z) i j I
    convert q using 2
    funext y
    rw [actualFaceReflectLinear_reads_same]
    rfl
  refine ⟨?_,actualFaceNullBlendedMetric_invariant G,?_⟩
  · intro i j
    have Q := actualFace_general_flat_switch_smooth_on_axis_ball actualFaceNullAngularSwitch
      actualFaceNullAngularSwitch_projection actualFaceNullAngularSwitch_scale
      actualFaceNullAngularSwitch_smoothOn_positive
      (fun y=>G y i j-actualGraphFaceMetricPull G y i j)
      O p R hp ko ((GT i j).sub (H i j)) (fun x hx z I=>Z x hx z i j I)
    exact ((H i j).mono (fun _ hx=>ko (ball_subset_closedBall hx))).add Q
  · intro x hx a b
    apply actualFaceNullBlendedMetric_same_closed_wedge G x a b
    intro z
    ext i j
    exact (sub_eq_zero.mp (Z x hx z i j [])).symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFaceReflectLinear_reads_same
#print axioms EMClassification.Tod4.actualFace_same_null_wedge_smooth_reflection_from_return
