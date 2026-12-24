import integration_tod3.SpinActualSpatialVolumeAtlas
import integration_tod3.PairedFluxActualLocalCutoffStokes

/-! Compact Stokes on one physical test region. Each local switched
contribution is already in the single physical volume; finite collar
sums therefore add without an extra chart-density or seam charge. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M]

structure ActualNativeSwitchedCollar (A : ActualSpatialMetricAtlas M) where
  p : M
  U : Set M
  meas : MeasurableSet U
  sub : U⊆(A.chart p).source
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ
  near : ℝ
  far : ℝ
  horiz₀ : left≤right
  horiz₁ : bottom≤top
  vert : near≤far
  box : (A.chart p) '' U=actualSpaceCubeEquiv ⁻¹'
    actualNativeSpinCollarBox left right bottom top near far
  sym : ∀ z∈(A.chart p).target,∀ i j,A.metric p z i j=A.metric p z j i
  pos : ∀ z∈(A.chart p).target,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p z) v
  first : SpaceModel→ℝ
  second : SpaceModel→ℝ
  cutoff : SpaceModel→ℝ
  E : SpaceModel→Tangent
  J : SpaceModel→Tangent
  dFirst : ContDiffOn ℝ ∞ first (A.chart p).target
  dSecond : ContDiffOn ℝ ∞ second (A.chart p).target
  dCutoff : ContDiff ℝ ∞ cutoff
  cCutoff : HasCompactSupport cutoff
  subCutoff : tsupport cutoff⊆(A.chart p).target
  dE : ∀ i,ContDiffOn ℝ ∞ (fun z=>E z i) (A.chart p).target
  dJ : ∀ i,ContDiffOn ℝ ∞ (fun z=>J z i) (A.chart p).target
  edge₀ : ∀ y t,cutoff (actualSpaceCubeCL.symm ((right,y),t))=0 ∧
    cutoff (actualSpaceCubeCL.symm ((left,y),t))=0
  edge₁ : ∀ x t,cutoff (actualSpaceCubeCL.symm ((x,top),t))=0 ∧
    cutoff (actualSpaceCubeCL.symm ((x,bottom),t))=0

def ActualNativeSwitchedCollar.field {A : ActualSpatialMetricAtlas M}
    (C : ActualNativeSwitchedCollar A) : SpaceModel→Tangent :=
  actualNativeSwitchVector C.first C.second C.E C.J

def ActualNativeSwitchedCollar.chartIntegrand {A : ActualSpatialMetricAtlas M}
    (C : ActualNativeSwitchedCollar A) (x : SpaceModel) : ℝ :=
  C.cutoff x*actualNativeSwitchIntrinsicDensity (A.metric C.p) C.first C.second C.E C.J x+
    dot (fun i=>normCutSpatialPartial C.cutoff x i) (C.field x)

def ActualNativeSwitchedCollar.face {A : ActualSpatialMetricAtlas M}
    (C : ActualNativeSwitchedCollar A) (r : ℝ) : ℝ :=
  ∫ q,C.cutoff (actualSpaceCubeCL.symm (q,r))*
    actualNativeSpinCollarFace (A.metric C.p) C.field r q
      ∂(actualSpinRectMeasure C.left C.right).prod (actualSpinRectMeasure C.bottom C.top)

theorem ActualNativeSwitchedCollar.actual_Stokes_in_common_volume
    {A : ActualSpatialMetricAtlas M} (C : ActualNativeSwitchedCollar A)
    (w : M→ℝ) (wm : Measurable w)
    (read : ∀ x∈C.U,w x=C.chartIntegrand (A.chart C.p x)) :
    (∫ x in C.U,w x ∂A.volume)=C.face C.far-C.face C.near := by
  rw [A.volume_chart_integral C.p C.meas C.sub w wm]
  have Z : ∀ z∈(A.chart C.p) '' C.U,
      actualHorizontalChartDensity (A.metric C.p) z*w ((A.chart C.p).symm z)=
        actualHorizontalChartDensity (A.metric C.p) z*C.chartIntegrand z := by
    rintro z ⟨x,hx,rfl⟩
    rw [(A.chart C.p).left_inv (C.sub hx),read x hx]
  have K : MeasurableSet ((A.chart C.p) '' C.U) :=
    nullArea_regular_image_borel (A.chart C.p) C.meas C.sub
  rw [setIntegral_congr_fun K Z,C.box]
  exact actual_native_cutoff_switch_Stokes_local (A.chart C.p).target
    (A.chart C.p).open_target (A.metric C.p) (A.metricSmooth C.p) C.sym C.pos
    C.first C.second C.cutoff C.E C.J C.dFirst C.dSecond C.dCutoff C.cCutoff C.subCutoff C.dE C.dJ
    C.left C.right C.bottom C.top C.near C.far C.horiz₀ C.horiz₁ C.vert C.edge₀ C.edge₁

theorem actual_native_Stokes_compact_physical_collar_sum {I : Type*}
    (t : Finset I) (A : ActualSpatialMetricAtlas M) (K : Set M) (Km : MeasurableSet K)
    (C : I→ActualNativeSwitchedCollar A) (D : M→ℝ) (w : I→M→ℝ)
    (sub : ∀ i∈t,(C i).U⊆K) (wm : ∀ i∈t,Measurable (w i))
    (int : ∀ i∈t,IntegrableOn (w i) K A.volume)
    (read : ∀ i∈t,∀ x∈(C i).U,w i x=(C i).chartIntegrand (A.chart (C i).p x))
    (off : ∀ i∈t,∀ x∈K,x∉(C i).U→w i x=0)
    (sum : ∀ x∈K,(∑ i∈t,w i x)=D x) :
    (∫ x in K,D x ∂A.volume)=∑ i∈t,((C i).face (C i).far-(C i).face (C i).near) := by
  rw [←setIntegral_congr_fun Km sum,integral_finsetSum t int]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _=(∫ x in (C i).U,w i x ∂A.volume) := by
      have W : ∀ x∈K,(C i).U.indicator (w i) x=w i x := by
        intro x hx
        by_cases h : x∈(C i).U
        · exact indicator_of_mem h _
        · rw [indicator_of_notMem h,off i hi x hx h]
      rw [←setIntegral_congr_fun Km W]
      rw [integral_indicator (C i).meas,Measure.restrict_restrict (C i).meas,inter_eq_self_of_subset_left (sub i hi)]
    _=_ := (C i).actual_Stokes_in_common_volume (w i) (wm i hi) (read i hi)

#print axioms ActualNativeSwitchedCollar.actual_Stokes_in_common_volume
#print axioms actual_native_Stokes_compact_physical_collar_sum
end
end EMClassification.Tod3.SwitchedFlux
