import integration_tod3.PairedFluxActualIntrinsicAtlas
import TOD4_GRAPH_ACTUAL_FILLING_SMOOTH_CORE_LINEAR_JET_R10
import TOD4_GRAPH_ACTUAL_FILLING_ENERGY_OVERLAP

/-! A native smooth trial's actual chart gradient is a single
covector. Thus the weighted inverse induced-metric energy is
that same pointwise scalar in every genuine overlapping chart. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

theorem actualFilling_native_true_gradient_same_coordinate_covector
    (A : ActualSpatialMetricAtlas B)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (u : B→ℝ) (U : ContMDiff CutModel 𝓘(ℝ) ∞ u)
    (p q x : B) (hx : x∈(A.chart p).source∩(A.chart q).source) :
    actualFillingChartGradient (A.chart p) u x=
      (actualSpatialJacobian (A.transition p q) (A.chart p x)).transpose.mulVec
        (actualFillingChartGradient (A.chart q) u x) := by
  let e := A.chart p
  let f := A.chart q
  let F := A.transition p q
  let y := e x
  let z := f x
  let v := u ∘ f.symm
  let w := u ∘ e.symm
  have zr : F y=z := A.transition_reads hx.1
  have zt : z∈f.target := f.map_source hx.2
  have d : DifferentiableAt ℝ v (F y) := by
    rw [zr]
    exact ((actualFilling_written_scalar_smooth_on_same_chart f (he q) u U).contDiffAt
      (f.open_target.mem_nhds zt)).differentiableAt (by simp)
  have germ : (v ∘ F)=ᶠ[𝓝 y] w := by
    filter_upwards [actual_spatialAtlas_local_written_overlap A p q x hx] with l hl
    change u (f.symm (f (e.symm l)))=u (e.symm l)
    rw [f.left_inv hl.2.2]
  funext i
  have r (j : Ix3) : actualFillingChartGradient f u x j=normCutSpatialPartial v z j := by
    unfold actualFillingChartGradient
    rw [ite_eq_left hx.2]
    rfl
  have wR : actualFillingChartGradient e u x i=normCutSpatialPartial w y i := by
    unfold actualFillingChartGradient
    rw [ite_eq_left hx.1]
    rfl
  have c := actual_spatial_chart_directional_chain F v y (A.transitionDiff p q x hx) d i
  have g := congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L (endUnitAxis i)) germ.fderiv_eq
  change normCutSpatialPartial (v ∘ F) y i=normCutSpatialPartial w y i at g
  change actualFillingChartGradient e u x i=(∑ j : Ix3,
     actualSpatialJacobian F y j i*actualFillingChartGradient f u x j)
  calc
    _=normCutSpatialPartial w y i := wR
    _=normCutSpatialPartial (fun z=>v (F z)) y i := g.symm
    _=∑ j : Ix3,actualSpatialJacobian F y j i * normCutSpatialPartial v (F y) j := c
    _=_ := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun r : ℝ=>actualSpatialJacobian F y j i*r)
        ((congrArg (fun z=>normCutSpatialPartial v z j) zr).trans (r j).symm)

theorem actualFilling_native_inverse_energy_same_original_overlap
    (A : ActualSpatialMetricAtlas B)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (u v : B→ℝ) (U : ContMDiff CutModel 𝓘(ℝ) ∞ u) (V : ContMDiff CutModel 𝓘(ℝ) ∞ v)
    (p q x : B) (hx : x∈(A.chart p).source∩(A.chart q).source) (w : ℝ) :
    w*actualFillingWrittenInverseEnergy ((A.metric p (A.chart p x))⁻¹)
      (actualFillingChartGradient (A.chart p) u x) (actualFillingChartGradient (A.chart p) v x)=
    w*actualFillingWrittenInverseEnergy ((A.metric q (A.chart q x))⁻¹)
      (actualFillingChartGradient (A.chart q) u x) (actualFillingChartGradient (A.chart q) v x) := by
  let y := A.chart p x
  let z := A.chart q x
  let F := A.transition p q
  let J := actualSpatialJacobian F y
  let g := A.metric q z
  let h := A.metric p y
  have zr : F y=z := A.transition_reads hx.1
  have hP : 0<h.det := A.metricPositive p y ((A.chart p).map_source hx.1)
  have gP : 0<g.det := A.metricPositive q z ((A.chart q).map_source hx.2)
  have H := A.metricTransition p q x hx
  have m : h=J.transpose*g*J := by
    change h=actualNativeSpatialMetricPull (A.metric q) F y at H
    rw [H]
    change (J.transpose*(A.metric q (F y))*J)=_
    rw [zr]
  have j : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro zero
    rw [m,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,zero,zero_mul,zero_mul] at hP
    exact (lt_irrefl _ hP)
  exact actualFilling_inverse_energy_preserves_same_shear_differentials g h J j
    (isUnit_iff_ne_zero.mpr gP.ne') (isUnit_iff_ne_zero.mpr hP.ne') m w _ _ _ _
    (actualFilling_native_true_gradient_same_coordinate_covector A he u U p q x hx)
    (actualFilling_native_true_gradient_same_coordinate_covector A he v V p q x hx)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_true_gradient_same_coordinate_covector
#print axioms EMClassification.Tod4.actualFilling_native_inverse_energy_same_original_overlap