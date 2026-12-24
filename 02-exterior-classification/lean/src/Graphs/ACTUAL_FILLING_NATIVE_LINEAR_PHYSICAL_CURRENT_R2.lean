import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C1_CURRENT_PIOLA_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_GRADIENT_OVERLAP_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WRITTEN_PRINCIPAL_SMOOTH_R2

/-! The linearized flux of a single smooth physical height
is the true inverse induced metric applied to its written
gradient, multiplied by its fixed scalar weight. The same
physical divergence therefore extends across every original
chart, not only those where a chosen partition is positive. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open EMClassification.Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

theorem actualFilling_inverse_metric_gradient_vector_transport
    (a a' J : Matrix Ix3 Ix3 ℝ) (Ju : IsUnit J.det)
    (Au : IsUnit a.det) (A'u : IsUnit a'.det) (E : a'=J.transpose*a*J)
    (v v' : Tangent) (V : v'=J.transpose.mulVec v) (w : ℝ) :
    w • a'⁻¹.mulVec v'=J⁻¹.mulVec (w • a⁻¹.mulVec v) := by
  have B := actualFilling_inverse_induced_metric_overlap a a' J Ju Au A'u E
  have p : a'⁻¹*J.transpose=J⁻¹*a⁻¹ := by
    calc
      _ = (J⁻¹*J)*(a'⁻¹*J.transpose) := by rw [Matrix.nonsing_inv_mul _ Ju,Matrix.one_mul]
      _ = J⁻¹*(J*a'⁻¹*J.transpose) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [B]
  rw [V,Matrix.mulVec_mulVec,p,Matrix.mulVec_smul,Matrix.mulVec_mulVec]

def actualFillingNativeLinearPhysicalFlux (A H : ActualSpatialMetricAtlas B)
    (w q : B→ℝ) (p : B) (y : SpaceModel) : Tangent :=
  w ((A.chart p).symm y) • ((H.metric p y)⁻¹).mulVec
    (fun j=>chartDirectional (endUnitAxis j) (q∘(A.chart p).symm) y)

theorem actualFilling_native_linear_physical_flux_same_chart_transition
    (A H : ActualSpatialMetricAtlas B) (HC : ∀ p,H.chart p=A.chart p)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (w q : B→ℝ) (Q : ContMDiff CutModel 𝓘(ℝ) ∞ q)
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
  have DD := actualFilling_native_true_gradient_same_coordinate_covector A he q Q p s x X
  rw [pRead,sRead] at DD
  change actualFillingNativeLinearPhysicalFlux A H w q p y=
    J⁻¹.mulVec (actualFillingNativeLinearPhysicalFlux A H w q s (F y))
  rw [v]
  unfold actualFillingNativeLinearPhysicalFlux
  change w ((A.chart p).symm (A.chart p x)) • _=J⁻¹.mulVec (w ((A.chart s).symm (A.chart s x)) • _)
  rw [(A.chart p).left_inv X.1,(A.chart s).left_inv X.2]
  exact actualFilling_inverse_metric_gradient_vector_transport (H.metric s z) (H.metric p y) J jU
    (isUnit_iff_ne_zero.mpr Hsz.ne') (isUnit_iff_ne_zero.mpr Hpy.ne') hY _ _ DD _

def actualFillingNativeLinearCurrent (A H : ActualSpatialMetricAtlas B) (HC : ∀ p,H.chart p=A.chart p)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (TC : ∀ p s x,x∈(A.chart p).source∩(A.chart s).source→
      ContDiffAt ℝ 2 (A.transition p s) (A.chart p x))
    (w q : B→ℝ) (W : ContMDiff CutModel 𝓘(ℝ) ∞ w) (Q : ContMDiff CutModel 𝓘(ℝ) ∞ q) :
    ActualFillingC1PhysicalCurrent A where
  field := actualFillingNativeLinearPhysicalFlux A H w q
  diff := by
    intro p i
    let O := (A.chart p).target
    have wc := actualFilling_written_scalar_smooth_on_same_chart (A.chart p) (he p) w W
    have qc := actualFilling_written_scalar_smooth_on_same_chart (A.chart p) (he p) q Q
    have invC : ∀ j,ContDiffOn ℝ ∞ (fun y=>(H.metric p y)⁻¹ i j) O := by
      simpa only [HC] using actualMatrix_inverse_coefficient_contDiffOn (H.chart p).target
        (H.metric p) (H.metricSmooth p) (fun y hy=>(H.metricPositive p y hy).ne') i
    have C (j : Ix3) : ContDiffOn ℝ ∞ (fun y=>(H.metric p y)⁻¹ i j*
        chartDirectional (endUnitAxis j) (q∘(A.chart p).symm) y) O :=
      (invC j).mul ((qc.fderiv_of_isOpen (A.chart p).open_target (m:=∞) (by simp)).clm_apply contDiffOn_const)
    have b : ContDiffOn ℝ ∞ (fun y=>∑ j : Ix3,(H.metric p y)⁻¹ i j*
        chartDirectional (endUnitAxis j) (q∘(A.chart p).symm) y) O := by
      simpa only [Fin.sum_univ_three] using ((C 0).add (C 1)).add (C 2)
    exact (wc.mul b).of_le (by simp)
  chartTwo := TC
  chartRead := actualFilling_native_linear_physical_flux_same_chart_transition A H HC he w q Q

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_inverse_metric_gradient_vector_transport
#print axioms EMClassification.Tod4.actualFillingNativeLinearCurrent