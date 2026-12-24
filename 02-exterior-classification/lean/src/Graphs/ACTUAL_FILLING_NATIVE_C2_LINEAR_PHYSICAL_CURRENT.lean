import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_LINEAR_PHYSICAL_CURRENT_R2

/-! The full Hölder inverse height is C², not initially smooth.
The true weighted gradient is still a C¹ physical current,
with the same inverse metric, density and chart transition. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

theorem actualFilling_written_scalar_C2_on_same_chart
    (e : OpenPartialHomeomorph B SpaceModel)
    (he : ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ e.symm e.target)
    (u : B→ℝ) (U : ContMDiff CutModel 𝓘(ℝ) 2 u) :
    ContDiffOn ℝ 2 (u∘e.symm) e.target :=
  contMDiffOn_iff_contDiffOn.mp (U.comp_contMDiffOn (he.of_le (by simp)))

theorem actualFilling_native_true_C2_gradient_same_coordinate_covector
    (A : ActualSpatialMetricAtlas B)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (u : B→ℝ) (U : ContMDiff CutModel 𝓘(ℝ) 2 u)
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
    exact ((actualFilling_written_scalar_C2_on_same_chart f (he q) u U).contDiffAt
      (f.open_target.mem_nhds zt)).differentiableAt (by norm_num)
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

theorem actualFilling_native_C2_linear_physical_flux_same_chart_transition
    (A H : ActualSpatialMetricAtlas B) (HC : ∀ p,H.chart p=A.chart p)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (w q : B→ℝ) (Q : ContMDiff CutModel 𝓘(ℝ) 2 q)
    (p s x : B) (X : x∈(A.chart p).source∩(A.chart s).source) :
    actualFillingNativeLinearPhysicalFlux A H w q p (A.chart p x)=
      actualNativeSpatialVectorPull (A.transition p s) (actualFillingNativeLinearPhysicalFlux A H w q s)
        (A.chart p x) := by
  let y := A.chart p x
  let z := A.chart s x
  let F := A.transition p s
  let J := actualSpatialJacobian F y
  have py : y∈(A.chart p).target := (A.chart p).map_source X.1
  have sz : z∈(A.chart s).target := (A.chart s).map_source X.2
  have v : F y=z := A.transition_reads X.1
  have HX : x∈(H.chart p).source∩(H.chart s).source := by simpa only [HC] using X
  have hY : H.metric p y=J.transpose*H.metric s z*J := by
    have lr := H.metricTransition p s x HX
    simp only [HC] at lr
    change H.metric p y=J.transpose*H.metric s (F y)*J at lr
    rwa [v] at lr
  have Hpy := H.metricPositive p y (by simpa only [HC] using py)
  have Hsz := H.metricPositive s z (by simpa only [HC] using sz)
  have jU : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro co
    rw [hY,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,co,zero_mul,zero_mul] at Hpy
    exact (lt_irrefl _ Hpy)
  have pRead : actualFillingChartGradient (A.chart p) q x=
      fun i=>chartDirectional (endUnitAxis i) (q∘(A.chart p).symm) y := by
    funext i
    unfold actualFillingChartGradient
    rw [ite_eq_left X.1]
  have sRead : actualFillingChartGradient (A.chart s) q x=
      fun i=>chartDirectional (endUnitAxis i) (q∘(A.chart s).symm) z := by
    funext i
    unfold actualFillingChartGradient
    rw [ite_eq_left X.2]
  have DD := actualFilling_native_true_C2_gradient_same_coordinate_covector A he q Q p s x X
  rw [pRead,sRead] at DD
  change actualFillingNativeLinearPhysicalFlux A H w q p y=
    J⁻¹.mulVec (actualFillingNativeLinearPhysicalFlux A H w q s (F y))
  rw [v]
  unfold actualFillingNativeLinearPhysicalFlux
  change w ((A.chart p).symm (A.chart p x)) • _=J⁻¹.mulVec (w ((A.chart s).symm (A.chart s x)) • _)
  rw [(A.chart p).left_inv X.1,(A.chart s).left_inv X.2]
  exact actualFilling_inverse_metric_gradient_vector_transport (H.metric s z) (H.metric p y) J jU
    (isUnit_iff_ne_zero.mpr Hsz.ne') (isUnit_iff_ne_zero.mpr Hpy.ne') hY _ _ DD _

def actualFillingNativeC2LinearCurrent (A H : ActualSpatialMetricAtlas B) (HC : ∀ p,H.chart p=A.chart p)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (TC : ∀ p s x,x∈(A.chart p).source∩(A.chart s).source→
      ContDiffAt ℝ 2 (A.transition p s) (A.chart p x))
    (w q : B→ℝ) (W : ContMDiff CutModel 𝓘(ℝ) ∞ w) (Q : ContMDiff CutModel 𝓘(ℝ) 2 q) :
    ActualFillingC1PhysicalCurrent A where
  field := actualFillingNativeLinearPhysicalFlux A H w q
  diff := by
    intro p i
    let O := (A.chart p).target
    have wc := actualFilling_written_scalar_smooth_on_same_chart (A.chart p) (he p) w W
    have qc := actualFilling_written_scalar_C2_on_same_chart (A.chart p) (he p) q Q
    have invC : ∀ j,ContDiffOn ℝ ∞ (fun y=>(H.metric p y)⁻¹ i j) O := by
      simpa only [HC] using actualMatrix_inverse_coefficient_contDiffOn (H.chart p).target
        (H.metric p) (H.metricSmooth p) (fun y hy=>(H.metricPositive p y hy).ne') i
    have C (j : Ix3) : ContDiffOn ℝ 1 (fun y=>(H.metric p y)⁻¹ i j*
        chartDirectional (endUnitAxis j) (q∘(A.chart p).symm) y) O :=
      ((invC j).of_le (by simp)).mul ((qc.fderiv_of_isOpen (A.chart p).open_target (m:=1) (by norm_num)).clm_apply contDiffOn_const)
    have b : ContDiffOn ℝ 1 (fun y=>∑ j : Ix3,(H.metric p y)⁻¹ i j*
        chartDirectional (endUnitAxis j) (q∘(A.chart p).symm) y) O := by
      simpa only [Fin.sum_univ_three] using ((C 0).add (C 1)).add (C 2)
    exact (wc.of_le (by simp)).mul b
  chartTwo := TC
  chartRead := actualFilling_native_C2_linear_physical_flux_same_chart_transition A H HC he w q Q

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_true_C2_gradient_same_coordinate_covector
#print axioms EMClassification.Tod4.actualFillingNativeC2LinearCurrent