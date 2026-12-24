import integration_tod3.RestActualSpatialTwoformCofactor
import integration_tod3.PairedFluxActualIntrinsicAtlas

/-! A genuinely closed, oriented physical two-form on the same
spatial section produces a genuine divergence-free vector for
the common atlas measure. This production is used for the
original corrected Komar form on a no-inner-end filling. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford SwitchedFlux Matrix
open scoped Topology BigOperators Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false

structure RestActualSpatialClosedOrientedTwo {M : Type*} [TopologicalSpace M]
    (A : ActualSpatialMetricAtlas M) where
  form : M→SpatialCov2
  smoothForm : ∀ p i j,ContDiffOn ℝ ∞ (fun y=>form p y i j) (A.chart p).target
  skew : ∀ p y,y∈(A.chart p).target→∀ i j,form p y i j= -form p y j i
  sign : M→SpaceModel→ℝ
  signLocal : ∀ p y,y∈(A.chart p).target→(sign p)=ᶠ[𝓝 y](fun _=>sign p y)
  signChange : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
    let J := actualSpatialJacobian (A.transition p q) (A.chart p x)
    sign p (A.chart p x)*J.det=sign q (A.chart q x)*|J.det|
  physicalPull : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
    let J := actualSpatialJacobian (A.transition p q) (A.chart p x)
    form p (A.chart p x)=J.transpose*form q (A.chart q x)*J
  closed : ∀ p y,y∈(A.chart p).target→
    (∑ i : Ix3,normCutSpatialPartial (fun z=>restActualSpatialCyclicDensity (form p z) i) y i)=0

def RestActualSpatialClosedOrientedTwo.writtenVector
    {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}
    (B : RestActualSpatialClosedOrientedTwo A) (p : M) (y : SpaceModel) : SpaceModel :=
  WithLp.toLp 2 (fun i=>B.sign p y*restActualSpatialCyclicDensity (B.form p y) i/
    actualHorizontalChartDensity (A.metric p) y)

theorem RestActualSpatialClosedOrientedTwo.writtenVector_smooth
    {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}
    (B : RestActualSpatialClosedOrientedTwo A) (p : M) :
    ContDiffOn ℝ ∞ (B.writtenVector p) (A.chart p).target := by
  let e := A.chart p
  have S : ContDiffOn ℝ ∞ (B.sign p) e.target := by
    intro y hy
    exact (contDiffAt_const.congr_of_eventuallyEq (B.signLocal p y hy)).contDiffWithinAt
  have D : ContDiffOn ℝ ∞ (actualHorizontalChartDensity (A.metric p)) e.target :=
    (actualMatrix_det_contDiffOn _ _ (A.metricSmooth p)).sqrt
      (fun y hy=>(A.metricPositive p y hy).ne')
  have C (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>(B.writtenVector p y) i) e.target :=
    (S.mul (B.smoothForm p (actualSpatialNext i) (actualSpatialPrev i))).div D
      (fun y hy=>(Real.sqrt_pos.mpr (A.metricPositive p y hy)).ne')
  rw [show B.writtenVector p=(fun y=>∑ i : Ix3,(B.writtenVector p y) i • endUnitAxis i) from
    funext (fun y=>(sum_smul_endUnitAxis (B.writtenVector p y)).symm)]
  exact ContDiffOn.sum (fun i _=>(C i).smul contDiffOn_const)

def RestActualSpatialClosedOrientedTwo.divergenceFree
    {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}
    (B : RestActualSpatialClosedOrientedTwo A) : RestActualSpatialDivergenceField A := by
  refine {
    vector := B.writtenVector
    smooth := B.writtenVector_smooth
    divergence := fun _=>0
    divContinuous := continuous_const
    changes := ?_
    actual_div := ?_ }
  · intro p q x hx
    let y := A.chart p x
    let z := A.chart q x
    let J := actualSpatialJacobian (A.transition p q) y
    let hp := A.metric p y
    let hq := A.metric q z
    have Y : y∈(A.chart p).target := (A.chart p).map_source hx.1
    have Z : z∈(A.chart q).target := (A.chart q).map_source hx.2
    have H : hp=J.transpose*hq*J := by
      have T := A.metricTransition p q x hx
      change hp=J.transpose*A.metric q (A.transition p q y)*J at T
      rwa [A.transition_reads hx.1] at T
    have J0 : IsUnit J.det := by
      apply isUnit_iff_ne_zero.mpr
      intro no
      have T := congrArg Matrix.det H
      rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,no,zero_mul,zero_mul] at T
      exact (A.metricPositive p y Y).ne' T
    have R := rest_actual_oriented_spatial_cyclic_true_vector_coordinates hq (B.form q z) J
      (B.sign p y) (B.sign q z) (A.metricPositive q z Z) J0 (B.signChange p q x hx) (B.skew q z Z)
    have L : J.mulVec (fun i=>B.writtenVector p y i)=fun i=>B.writtenVector q z i := by
      change J.mulVec (fun i=>B.sign p y*restActualSpatialCyclicDensity (B.form p y) i/
        Real.sqrt hp.det)=fun i=>B.sign q z*restActualSpatialCyclicDensity (B.form q z) i/Real.sqrt hq.det
      rw [H,B.physicalPull p q x hx]
      exact R
    change fderiv ℝ (A.transition p q) y (B.writtenVector p y)=B.writtenVector q z
    ext i
    have K := congrFun (actual_spatial_transfer_vector (fderiv ℝ (A.transition p q) y) (B.writtenVector p y)) i
    exact K.symm.trans (congrFun L i)
  · intro p y hy
    let e := A.chart p
    let ρ := actualHorizontalChartDensity (A.metric p)
    let J := fun i z=>restActualSpatialCyclicDensity (B.form p z) i
    let s := B.sign p y
    have E (i : Ix3) : (fun z=>ρ z*B.writtenVector p z i)=ᶠ[𝓝 y] (fun z=>s*J i z) := by
      have T : ∀ᶠ z in 𝓝 y,z∈e.target := e.open_target.mem_nhds hy
      filter_upwards [T,B.signLocal p y hy] with z hz hs
      change ρ z*(B.sign p z*J i z/ρ z)=s*J i z
      have ρ0 : ρ z≠0 := (Real.sqrt_pos.mpr (A.metricPositive p z hz)).ne'
      rw [hs]
      change ρ z*(s*J i z/ρ z)=s*J i z
      calc
        _= (ρ z/ρ z)*(s*J i z) := by ring
        _=_ := by rw [div_self ρ0,one_mul]
    have R (i : Ix3) : normCutSpatialPartial (fun z=>ρ z*B.writtenVector p z i) y i=
        s*normCutSpatialPartial (J i) y i := by
      have d := (((B.smoothForm p (actualSpatialNext i) (actualSpatialPrev i)) y hy).contDiffAt
        (e.open_target.mem_nhds hy)).differentiableAt (by simp)
      have Q := (d.hasFDerivAt.const_mul s).fderiv
      change fderiv ℝ (fun z=>s*J i z) y=_ at Q
      unfold normCutSpatialPartial
      rw [(E i).fderiv_eq,Q,_root_.smul_apply,smul_eq_mul]
      rfl
    change (∑ i : Ix3,normCutSpatialPartial (fun z=>ρ z*B.writtenVector p z i) y i)=ρ y*0
    simp_rw [R,←Finset.mul_sum]
    change s*(∑ i : Ix3,normCutSpatialPartial (fun z=>restActualSpatialCyclicDensity (B.form p z) i) y i)=ρ y*0
    rw [B.closed p y hy,mul_zero,mul_zero]

#print axioms RestActualSpatialClosedOrientedTwo.writtenVector_smooth
#print axioms RestActualSpatialClosedOrientedTwo.divergenceFree
end
end EMClassification.Tod3.RestHarmonic
