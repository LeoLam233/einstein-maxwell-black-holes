import integration_tod3.StationaryActualBoxCorrectedRead
import integration_tod3.StationaryActualMovedKillingRead
import TOD4_ERNST_REAL_IMAGINARY_R3

/-! The original Ernst potential in the actual oriented affine
chart, including the true corrected twist derivative and the
real norm identity. No source-free replacement of the metric is
made when producing its smoothness and contractions. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform StationaryPrimitive
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p : H.outside}

def ActualAffinePhysicalBox.ernstReal (W : ActualAffinePhysicalBox H p)
    (a b : M→ℝ) (x : SpaceTimeModel) : ℝ :=
  -W.metric x 0 0-(W.readScalar a x)^2-(W.readScalar b x)^2
def ActualAffinePhysicalBox.originalErnst (W : ActualAffinePhysicalBox H p)
    (a b ψ : M→ℝ) : SpaceTimeModel→ℂ :=
  actualScalarPair (W.ernstReal a b) (W.readScalar ψ)

theorem ActualAffinePhysicalBox.originalErnst_norm (W : ActualAffinePhysicalBox H p)
    (a b ψ : M→ℝ) (x : SpaceTimeModel) :
    stationaryNorm (W.metric x) stationTime=
      1-2*(originalU (W.originalErnst a b ψ) x).re+Complex.normSq (W.originalPhi a b x) := by
  rw [actual_norm_stationTime_is_coordinate]
  unfold originalU originalErnst originalPhi actualScalarPair ernstReal
  simp [Complex.normSq_apply]
  ring

theorem ActualAffinePhysicalBox.Killing_time_reads_normDerivative
    (W : ActualAffinePhysicalBox H p) (x : SpaceTimeModel) (hx : x∈W.dom) (i : Ix4) :
    W.killing x 0 i = chartPartial (fun y=> -W.metric y 0 0) x i := by
  have md : DifferentiableOn ℝ (fun y=> W.metric y 0 i) W.dom :=
    (W.pull_smooth H.g H.g_smooth 0 i).differentiableOn (by simp)
  have dz : chartPartial (fun y=> W.metric y 0 i) x 0=0 :=
    actual_translationInvariant_direction_zero (eAxis 0) (fun y=>W.metric y 0 i)
      W.dom W.dom_open (W.stationary_original_tensor H.g H.metric_stationary 0 i) md x hx
  have D : DifferentiableAt ℝ (fun y=>W.metric y 0 0) x :=
    ((W.pull_smooth H.g H.g_smooth 0 0 x hx).contDiffAt
    (W.dom_open.mem_nhds hx)).differentiableAt (by simp)
  have dn : chartPartial (fun y=> -W.metric y 0 0) x i=
      -chartPartial (fun y=>W.metric y 0 0) x i := by
    unfold chartPartial
    exact congrArg (fun L : SpaceTimeModel→L[ℝ] ℝ=>L (eAxis i)) D.hasFDerivAt.neg.fderiv
  change chartPartial (fun y=>W.metric y 0 i) x 0-
    chartPartial (fun y=>W.metric y 0 0) x i=_
  rw [dz,zero_sub,dn]

theorem ActualAffinePhysicalBox.originalErnst_stationary (W : ActualAffinePhysicalBox H p)
    (a b ψ : M→ℝ)
    (sta : ∀ x∈H.outside,∀ t,a (H.flow.eval t x)=a x)
    (stb : ∀ x∈H.outside,∀ t,b (H.flow.eval t x)=b x)
    (sts : ∀ x∈H.outside,∀ t,ψ (H.flow.eval t x)=ψ x) :
    translationInvariantOn (eAxis 0) (W.originalErnst a b ψ) W.dom := by
  intro t x hx ht
  have A := W.scalar_stationary a sta t x hx ht
  have B := W.scalar_stationary b stb t x hx ht
  have S := W.scalar_stationary ψ sts t x hx ht
  have G := W.stationary_original_tensor H.g H.metric_stationary 0 0 t x hx ht
  change W.metric (x+t • eAxis 0) 0 0=W.metric x 0 0 at G
  change W.readScalar a (x+t • eAxis 0)=W.readScalar a x at A
  change W.readScalar b (x+t • eAxis 0)=W.readScalar b x at B
  have RR : W.ernstReal a b (x+t • eAxis 0)=W.ernstReal a b x := by
    unfold ernstReal
    rw [G,A,B]
  exact congrArg₂ Complex.mk RR S

set_option maxHeartbeats 960000 in
theorem ActualAffinePhysicalBox.originalErnst_connected
    (W : ActualAffinePhysicalBox H p) (o : ActualOrientationOn H.outside)
    (orient : ∀ x∈W.dom,0<o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det)
    (a b ψ : M→ℝ)
    (ha : ∀ x∈H.outside,HasMFDerivAt STModel RModel a x (H.F x (H.T x)))
    (hb : ∀ x∈H.outside,HasMFDerivAt STModel RModel b x (Tod4.actualOrientedDual o H.g H.F x (H.T x)))
    (hψ : ∀ x∈H.outside,HasMFDerivAt STModel RModel ψ x
      (Tod4.actualCorrectedTwistTwo H o a b x (H.T x))) :
    ContDiffOn ℝ ∞ (W.originalErnst a b ψ) W.dom ∧
      ∀ x∈W.dom,iTwo (realToComplexSlot stationTime) (W.originalCorrected a b x)=
        chartPotentialOne (W.originalErnst a b ψ) x := by
  let A := W.readScalar a
  let B := W.readScalar b
  let C := W.readScalar ψ
  let N := fun y=> -W.metric y 0 0
  let F := W.pullOriginal H.F
  let D := hodgeTwo W.metric F
  let P := W.originalCorrected a b
  have hPhi := (W.originalPhi_connected o orient a b ha hb).1
  have aS : ContDiffOn ℝ ∞ A W.dom := Complex.reCLM.contDiff.comp_contDiffOn hPhi
  have bS : ContDiffOn ℝ ∞ B W.dom := Complex.imCLM.contDiff.comp_contDiffOn hPhi
  have nS : ContDiffOn ℝ ∞ N W.dom := (W.pull_smooth H.g H.g_smooth 0 0).neg
  have eR : ContDiffOn ℝ ∞ (W.ernstReal a b) W.dom := (nS.sub (aS.pow 2)).sub (bS.pow 2)
  have psi := W.scalar_derivative_reads ψ (Tod4.actualCorrectedTwistTwo H o a b) hψ
  have gradC (x : SpaceTimeModel) (hx : x∈W.dom) (i : Ix4) :
      chartPartial C x i=(P x 0 i).im :=
    ((psi x hx).2 i).trans (W.originalCorrected_im_physical o orient a b x hx 0 i).symm
  have eI : ContDiffOn ℝ ∞ C W.dom := actual_chart_scalar_smooth_from_partial C W.dom W.dom_open
    (fun x hx=>(psi x hx).1)
    (fun i=>(Complex.imCLM.contDiff.comp_contDiffOn (W.originalCorrected_smooth a b hPhi 0 i)).congr
      (fun x hx=>gradC x hx i))
  have E := actual_scalarPair_smooth (W.ernstReal a b) C W.dom eR eI
  refine ⟨E,?_⟩
  intro x hx
  have normGrad := W.Killing_time_reads_normDerivative x hx
  have gradA := (W.scalar_derivative_reads a H.F ha x hx).2
  have gradB (i : Ix4) : chartPartial B x i=D x 0 i :=
    ((W.scalar_derivative_reads b (Tod4.actualOrientedDual o H.g H.F) hb x hx).2 i).trans
      (W.actual_dual_in_chart o orient H.F x hx 0 i).symm
  have gradR (i : Ix4) : chartPartial (W.ernstReal a b) x i=(P x 0 i).re := by
    have nD := ((nS x hx).contDiffAt (W.dom_open.mem_nhds hx)).differentiableAt (by simp)
    have aD := ((aS x hx).contDiffAt (W.dom_open.mem_nhds hx)).differentiableAt (by simp)
    have bD := ((bS x hx).contDiffAt (W.dom_open.mem_nhds hx)).differentiableAt (by simp)
    have Q := Tod4.chartPartial_ernstReal N A B x i nD aD bD
    change chartPartial (W.ernstReal a b) x i=_
    change chartPartial (W.ernstReal a b) x i=chartPartial N x i-
      2*(A x*chartPartial A x i+B x*chartPartial B x i) at Q
    rw [Q,←normGrad i,gradA i,gradB i]
    exact (W.originalCorrected_slots a b x 0 i).1.symm
  have pRead : actualComplexPair (readRealTwo P) (readImagTwo P) x=P x := by
    funext i j
    apply Complex.ext <;> rfl
  have eq := actual_complex_pair_clock_contract (readRealTwo P) (readImagTwo P) (W.ernstReal a b) C x
    (((E x hx).contDiffAt (W.dom_open.mem_nhds hx)).differentiableAt (by simp)) gradR (gradC x hx)
  rw [pRead] at eq
  exact eq

#print axioms ActualAffinePhysicalBox.originalErnst_norm
#print axioms ActualAffinePhysicalBox.originalErnst_connected
#print axioms ActualAffinePhysicalBox.originalErnst_stationary
end
end EMClassification.Tod3.ChartCovariance

