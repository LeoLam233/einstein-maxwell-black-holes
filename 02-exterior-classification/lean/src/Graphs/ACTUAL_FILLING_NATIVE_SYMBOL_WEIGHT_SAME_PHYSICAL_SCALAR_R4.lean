import integration_tod3.SpinActualSpatialJacobianPiola
import integration_tod3.SpinActualSpatialVolumeAtlas
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_FIXED_VOLUME_SYMBOL_EXACT
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_WRITTEN_PRINCIPAL_SMOOTH_R2

/-! The physical pressure and both true spatial volume
densities produce a single smooth positive weight for the
linearized compact graph current, with the actual reference
volume fixed before the slope varies. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace Matrix
open EMClassification.Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]

def actualFillingNativeWrittenSymbolWeight
    (A H : ActualSpatialMetricAtlas B) (P : B→SpaceModel→ℝ) (p : B) (y : SpaceModel) : ℝ :=
  actualHorizontalChartDensity (H.metric p) y/actualHorizontalChartDensity (A.metric p) y*(P p y)⁻¹

def actualFillingNativePhysicalSymbolWeight
    (A H : ActualSpatialMetricAtlas B) (P : B→SpaceModel→ℝ) (x : B) : ℝ :=
  actualFillingNativeWrittenSymbolWeight A H P x (A.chart x x)

set_option maxHeartbeats 2420000 in
theorem actualFilling_native_symbol_weight_same_written_positive_smooth
    (A H : ActualSpatialMetricAtlas B) (HC : ∀ p,H.chart p=A.chart p)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (P : B→SpaceModel→ℝ) (PS : ∀ p,ContDiffOn ℝ ∞ (P p) (A.chart p).target)
    (P₀ : ∀ p y,y∈(A.chart p).target→0<P p y)
    (PC : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→P p (A.chart p x)=P q (A.chart q x)) :
    let w := actualFillingNativePhysicalSymbolWeight A H P
    (∀ p y,y∈(A.chart p).target→
      w ((A.chart p).symm y)=actualFillingNativeWrittenSymbolWeight A H P p y) ∧
    (∀ x,0<w x) ∧ ContMDiff CutModel 𝓘(ℝ) ∞ w := by
  intro w
  let r := actualFillingNativeWrittenSymbolWeight A H P
  have image (p q x : B) (X : x∈(A.chart p).source∩(A.chart q).source) :
      r p (A.chart p x)=r q (A.chart q x) := by
    let y := A.chart p x
    let z := A.chart q x
    let J := actualSpatialJacobian (A.transition p q) y
    have R := A.transition_reads (q:=q) X.1
    have tA : A.metric p y=J.transpose*A.metric q z*J := by
      have h := A.metricTransition p q x X
      change A.metric p y=J.transpose*A.metric q (A.transition p q y)*J at h
      rwa [R] at h
    have HX : x∈(H.chart p).source∩(H.chart q).source := by simpa only [HC] using X
    have tH : H.metric p y=J.transpose*H.metric q z*J := by
      have h := H.metricTransition p q x HX
      have HT : H.transition p q=A.transition p q := by
        funext t
        simp only [ActualSpatialMetricAtlas.transition,HC]
      change H.metric p (H.chart p x)=actualNativeSpatialMetricPull (H.metric q)
        (H.transition p q) (H.chart p x) at h
      rw [HC p,HT] at h
      change H.metric p y=J.transpose*H.metric q (A.transition p q y)*J at h
      rwa [R] at h
    have d : J.det≠0 := by
      intro Z
      have Y := A.metricPositive p y ((A.chart p).map_source X.1)
      rw [tA,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Z,zero_mul,zero_mul] at Y
      exact (lt_irrefl _ Y)
    change Real.sqrt (H.metric p y).det/Real.sqrt (A.metric p y).det*(P p y)⁻¹=
      Real.sqrt (H.metric q z).det/Real.sqrt (A.metric q z).det*(P q z)⁻¹
    rw [tH,tA,actualFilling_stationary_pull_spatial_density J (H.metric q z),
      actualFilling_stationary_pull_spatial_density J (A.metric q z),mul_div_mul_left _ _ (abs_pos.mpr d).ne',PC p q x X]
  have rd (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      w ((A.chart p).symm y)=r p y := by
    let x := (A.chart p).symm y
    have h := image x p x ⟨A.memSource x,(A.chart p).map_target Y⟩
    change w x=r p (A.chart p x) at h
    rwa [(A.chart p).right_inv Y] at h
  refine ⟨rd,?_,?_⟩
  · intro x
    let y := A.chart x x
    have Y := (A.chart x).map_source (A.memSource x)
    have HY : y∈(H.chart x).target := by simpa only [HC] using Y
    exact mul_pos (div_pos (Real.sqrt_pos.mpr (H.metricPositive x y HY))
      (Real.sqrt_pos.mpr (A.metricPositive x y Y))) (inv_pos.mpr (P₀ x y Y))
  · intro x
    let e := A.chart x
    have X := A.memSource x
    let a := actualHorizontalChartDensity (A.metric x)
    let h := actualHorizontalChartDensity (H.metric x)
    have aS : ContDiffOn ℝ ∞ a e.target :=
      (actualMatrix_det_contDiffOn e.target (A.metric x) (A.metricSmooth x)).sqrt
        (fun y Y=>(A.metricPositive x y Y).ne')
    have hS : ContDiffOn ℝ ∞ h e.target := by
      have q := (actualMatrix_det_contDiffOn (H.chart x).target (H.metric x) (H.metricSmooth x)).sqrt
        (fun y Y=>(H.metricPositive x y Y).ne')
      change ContDiffOn ℝ ∞ (fun y=>Real.sqrt (H.metric x y).det) (A.chart x).target
      rwa [HC x] at q
    have rS : ContDiffOn ℝ ∞ (r x) e.target :=
      (hS.div aS (fun y Y=>(Real.sqrt_pos.mpr (A.metricPositive x y Y)).ne')).mul
        ((PS x).inv (fun y Y=>(P₀ x y Y).ne'))
    have rC : ContMDiffOn CutModel 𝓘(ℝ) ∞ (r x∘e) e.source :=
      (contMDiffOn_iff_contDiffOn.mpr rS).comp (hq x) e.mapsTo
    have eq : w=ᶠ[𝓝 x] r x∘e := by
      filter_upwards [e.open_source.eventually_mem X] with v Y
      exact (congrArg w (e.left_inv Y).symm).trans (rd x (e v) (e.map_source Y))
    exact (rC.contMDiffAt (e.open_source.mem_nhds X)).congr_of_eventuallyEq eq

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_symbol_weight_same_written_positive_smooth
