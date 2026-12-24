import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_GRAPH_SLOPE_SAME_C2_HEIGHT_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_TRUE_HEIGHT_RAY_COEFFICIENTS_R2

/-! Vary the same physical height by t v. The fiberwise chart slope
is the exact original ray from the two actual height gradients;
there is no independently prescribed perturbation covector. -/
namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Metric ContinuousLinearMap
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B]

theorem actualFilling_written_slope_ray_from_same_two_physical_heights
    (A : ActualSpatialMetricAtlas B) (u v : B→ℝ) (r : B→SpaceModel→SpaceTimeModel)
    (rR : ∀ p y,y∈(A.chart p).target→(actualAxisRepack (r p y)).2=y)
    (U : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (V : ∀ p,ContDiffOn ℝ 2 (v∘(A.chart p).symm) (A.chart p).target)
    (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) (t : ℝ) (j : Ix3) :
    actualFillingNativeGraphSlope A (fun x=>u x+t*v x) p (r p y) j=
      actualFillingSameWrittenSlopeRay (actualFillingNativeGraphSlope A u p)
        (actualFillingNativeGraphSlope A v p) t (r p y) j := by
  let φ := (A.chart p).symm
  let a := u∘φ
  let b := v∘φ
  have ua : DifferentiableAt ℝ a y := ((U p).contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by norm_num)
  have va : DifferentiableAt ℝ b y := ((V p).contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by norm_num)
  let δ := fderiv ℝ a y+t • fderiv ℝ b y
  have D : HasFDerivAt (fun z=>(u (φ z))+t*v (φ z)) δ y :=
    ua.hasFDerivAt.add (va.hasFDerivAt.const_smul t)
  have A₁ (w : B→ℝ) : actualFillingNativeGraphSlope A w p (r p y) j=
      (fderiv ℝ (w∘φ) y) (endUnitAxis j) := by
    unfold actualFillingNativeGraphSlope chartDirectional
    rw [rR p y Y]
  unfold actualFillingSameWrittenSlopeRay
  rw [A₁,A₁,A₁]
  change (fderiv ℝ (fun z=>u (φ z)+t*v (φ z)) y) (endUnitAxis j)=_
  rw [D.fderiv]
  change δ (endUnitAxis j)=(fderiv ℝ a y) (endUnitAxis j)+t*(fderiv ℝ b y) (endUnitAxis j)
  simp only [δ,_root_.add_apply,smul_apply,smul_eq_mul]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_written_slope_ray_from_same_two_physical_heights