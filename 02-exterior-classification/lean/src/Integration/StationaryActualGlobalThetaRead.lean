import integration_tod3.StationaryActualLocalActionFromPhysicalInput
import integration_tod3.StationaryActualBoxCorrectedRead

/-! The one global physical two-form Theta_s from C30R (rotation),
before any periods are killed or `chi_s` is divided out. Its read
into every actual oriented stationary box is precisely the form
that produced that box's local primitive. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform Tod4
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p : H.outside}

def actualPhysicalErnst (H : ClassificationInput (M:=M) (S:=S)) (a b ψ : M→ℝ) (y : M) : ℂ :=
  ⟨-(H.g y (H.T y) (H.T y))-(a y)^2-(b y)^2,ψ y⟩

def actualPhysicalChi (H : ClassificationInput (M:=M) (S:=S))
    (a b ψ : M→ℝ) (s : ℝ) (y : M) : ℂ :=
  denominator ((1-actualPhysicalErnst H a b ψ y)/2) (s:ℂ)

def actualPhysicalCorrectedRe (H : ClassificationInput (M:=M) (S:=S))
    (o : ActualOrientationOn H.outside) (a b : M→ℝ) : MetricField M :=
  fun y=>actualOriginalKillingTensor H y-
    (2:ℝ) • (a y • H.F y+b y • actualOrientedDual o H.g H.F y)

def actualPhysicalTheta (H : ClassificationInput (M:=M) (S:=S))
    (o : ActualOrientationOn H.outside) (a b ψ : M→ℝ) (s : ℝ) : MetricField M :=
  fun y=>(s-1) • ((actualPhysicalChi H a b ψ s y).re • actualPhysicalCorrectedRe H o a b y+
    (actualPhysicalChi H a b ψ s y).im • actualCorrectedTwistTwo H o a b y)

theorem ActualAffinePhysicalBox.metric_clock_reads_original (W : ActualAffinePhysicalBox H p)
    (x : SpaceTimeModel) (hx : x∈W.dom) :
    W.metric x 0 0=H.g (W.read x).val (H.T (W.read x).val) (H.T (W.read x).val) := by
  let e := extChartAt STModel p.val
  let y := (W.read x).val
  let z := W.coordinates x
  have dx := W.chart_original_domain hx
  have ff := ((W.coordinates_smooth x hx).contDiffAt (W.dom_open.mem_nhds hx)).differentiableAt (by simp)
  have P := actual_coordinatePull_chartB W.coordinates (coordTensor H.g p.val) x ff 0 0
  have tijd := W.generator_coordinate x hx
  change W.metric x 0 0=_ at P
  rw [tijd] at P
  have ey : e.symm z=y := e.left_inv (W.physical x hx)
  have R : writtenGenerator H.flow p.val z=chartForward p.val y (H.T y) := by
    rw [writtenGenerator_eq_actual H p.val z dx.1]
    change mfderiv STModel 𝓘(ℝ,SpaceTimeModel) e (e.symm z) (H.T (e.symm z))=_
    rw [ey]
    rfl
  change W.metric x 0 0=chartB (coordTensor H.g p.val) z
    (writtenGenerator H.flow p.val z) (writtenGenerator H.flow p.val z) at P
  rw [R] at P
  exact P.trans (H.chartPair p.val (W.physical x hx) (H.T y) (H.T y))

theorem ActualAffinePhysicalBox.ernst_reads_global (W : ActualAffinePhysicalBox H p)
    (a b ψ : M→ℝ) (x : SpaceTimeModel) (hx : x∈W.dom) :
    W.originalErnst a b ψ x=actualPhysicalErnst H a b ψ (W.read x).val := by
  unfold ActualAffinePhysicalBox.originalErnst ActualAffinePhysicalBox.ernstReal
    actualScalarPair ActualAffinePhysicalBox.readScalar actualPhysicalErnst
  apply Complex.ext
  · exact congrArg (fun v : ℝ=> -v-(a (W.read x).val)^2-(b (W.read x).val)^2)
      (W.metric_clock_reads_original x hx)
  · rfl

theorem actual_originalTheta_real_slots (U : SpaceTimeModel→ℂ) (B : SpaceTimeModel→Two) (s : ℝ)
    (x : SpaceTimeModel) (i j : Ix4) :
    (registeredPrimitiveTheta U B s x i j).re=(s-1)*
      ((registeredChiParameter U x s).re*(B x i j).re+
        (registeredChiParameter U x s).im*(B x i j).im) := by
  have e : (((s:ℂ)-1)/2)=((((s-1)/2 : ℝ)):ℂ) := by push_cast; norm_num
  unfold registeredPrimitiveTheta registeredChiParameter registeredPrimitiveChi thetaForm scaleForm
  rw [e]
  simp only [Complex.star_def,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.conj_re,
    Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem actual_originalCorrectedRe_chart (H : ClassificationInput (M:=M) (S:=S))
    (o : ActualOrientationOn H.outside) (a b : M→ℝ) (p : M) (x : SpaceTimeModel)
    (hx : x∈(extChartAt STModel p).target) :
    coordTensor (actualPhysicalCorrectedRe H o a b) p x=actualOldCorrectedRe H o a b p x := by
  ext i j
  have K : coordTensor (actualOriginalKillingTensor H) p x i j=
      writtenKillingTwo (coordTensor H.g p) (writtenGenerator H.flow p) x i j :=
    actualKillingTwo_is_exteriorOne H p x hx i j
  unfold actualOldCorrectedRe Tod4.correctedByTwo Tod4.scalarCov2
  simp only [Function.comp_apply]
  have e : coordTensor (actualPhysicalCorrectedRe H o a b) p x i j=
      coordTensor (actualOriginalKillingTensor H) p x i j-
       2*(a ((extChartAt STModel p).symm x)*coordTensor H.F p x i j+
         b ((extChartAt STModel p).symm x)*coordTensor (actualOrientedDual o H.g H.F) p x i j) := by
    simp only [actualPhysicalCorrectedRe,coordTensor,sub_apply,smul_apply,add_apply,smul_eq_mul]
  rw [e]
  change coordTensor (actualOriginalKillingTensor H) p x i j - _=_
  rw [K]

theorem actual_pullOriginal_scalar_pair (W : ActualAffinePhysicalBox H p)
    (A B : MetricField M) (a b : M→ℝ) (x : SpaceTimeModel) (hx : x∈W.dom) :
    W.pullOriginal (fun y=>a y • A y+b y • B y) x=
      a (W.read x).val • W.pullOriginal A x+b (W.read x).val • W.pullOriginal B x := by
  let z := W.coordinates x
  let y := (W.read x).val
  let J := actualChartJacobian W.coordinates x
  have coord : coordTensor (fun y=>a y • A y+b y • B y) p.val z=
      a y • coordTensor A p.val z+b y • coordTensor B p.val z := by
    have hy : (extChartAt STModel p.val).symm z=y:= (extChartAt STModel p.val).left_inv (W.physical x hx)
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,coordTensor,hy,add_apply,smul_apply]
  change J.transpose*coordTensor (fun y=>a y • A y+b y • B y) p.val z*J=_
  rw [coord,mul_add,add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul]
  rfl

theorem actual_pullOriginal_scalar (W : ActualAffinePhysicalBox H p)
    (A : MetricField M) (a : M→ℝ) (x : SpaceTimeModel) (hx : x∈W.dom) :
    W.pullOriginal (fun y=>a y • A y) x=a (W.read x).val • W.pullOriginal A x := by
  let z := W.coordinates x
  let y := (W.read x).val
  let J := actualChartJacobian W.coordinates x
  have coord : coordTensor (fun y=>a y • A y) p.val z=a y • coordTensor A p.val z := by
    have hy : (extChartAt STModel p.val).symm z=y := (extChartAt STModel p.val).left_inv (W.physical x hx)
    ext i j
    simp only [Matrix.smul_apply,coordTensor,hy,smul_apply]
  change J.transpose*(coordTensor (fun y=>a y • A y) p.val z)*J=_
  rw [coord,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem ActualAffinePhysicalBox.physicalTheta_reads_registered
    (W : ActualAffinePhysicalBox H p) (o : ActualOrientationOn H.outside)
    (orient : ∀ x∈W.dom,0<o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det)
    (a b ψ : M→ℝ) (s : ℝ) (x : SpaceTimeModel) (hx : x∈W.dom) (i j : Ix4) :
    W.pullOriginal (actualPhysicalTheta H o a b ψ s) x i j=
      (registeredPrimitiveTheta (originalU (W.originalErnst a b ψ)) (W.originalCorrected a b) s x i j).re := by
  let χ := actualPhysicalChi H a b ψ s
  let HR := actualPhysicalCorrectedRe H o a b
  let HI := actualCorrectedTwistTwo H o a b
  have c : χ (W.read x).val=registeredChiParameter (originalU (W.originalErnst a b ψ)) x s := by
    unfold χ actualPhysicalChi registeredChiParameter originalU
    rw [W.ernst_reads_global a b ψ x hx]
  have R : W.pullOriginal HR x i j=(W.originalCorrected a b x i j).re :=
    (congrArg (fun K : Mat=>K i j) (actual_coordinatePull_point_congr (coordTensor HR p.val)
      (actualOldCorrectedRe H o a b p.val) W.coordinates x
      (actual_originalCorrectedRe_chart H o a b p.val _ (W.chart_original_domain hx).1))).trans
      (W.originalCorrected_reads_old o orient a b x hx i j).1.symm
  have I : W.pullOriginal HI x i j=(W.originalCorrected a b x i j).im :=
    (W.originalCorrected_im_physical o orient a b x hx i j).symm
  change W.pullOriginal (fun y=>(s-1) • ((χ y).re • HR y+(χ y).im • HI y)) x i j=_
  rw [actual_pullOriginal_scalar W _ (fun _=>s-1) x hx,
    actual_pullOriginal_scalar_pair W HR HI (fun y=>(χ y).re) (fun y=>(χ y).im) x hx]
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,R,I,c,actual_originalTheta_real_slots]

#print axioms ActualAffinePhysicalBox.metric_clock_reads_original
#print axioms ActualAffinePhysicalBox.ernst_reads_global
#print axioms ActualAffinePhysicalBox.physicalTheta_reads_registered
end
end EMClassification.Tod3.ChartCovariance

