import integration_tod3.StationaryActualBoxMaxwellInput
import integration_tod3.StationaryActualBoxKilling
import TOD4_CORRECTED_ORIGINAL_H_CLOSED_R7
import TOD4_GLOBAL_ERNS_TWIST_PRIMITIVE_R3

/-! Original C30R corrected complex Killing field in the true
adapted chart. The real and imaginary rows are precisely the
same physical corrected tensors consumed by the manuscript. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform StationaryPrimitive
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p : H.outside}

def ActualAffinePhysicalBox.originalCorrected (W : ActualAffinePhysicalBox H p)
    (a b : M→ℝ) (y : SpaceTimeModel) : Two :=
  subtractComplexField (actualWrittenComplexField W.metric W.killing y)
    (W.originalMaxwell y) (2*star (W.originalPhi a b y))

theorem actual_coordinatePull_corrected (K F G : Cov2) (a b : SpaceTimeModel→ℝ)
    (f : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel) (i j : Ix4) :
    actualCoordinatePull f (Tod4.correctedByTwo K (Tod4.scalarCov2 a F) (Tod4.scalarCov2 b G)) x i j=
      actualCoordinatePull f K x i j-
        2*(a (f x)*actualCoordinatePull f F x i j+b (f x)*actualCoordinatePull f G x i j) := by
  let J := actualChartJacobian f x
  have e : Tod4.correctedByTwo K (Tod4.scalarCov2 a F) (Tod4.scalarCov2 b G) (f x)=
      K (f x)-(2:ℝ) • (a (f x) • F (f x)+b (f x) • G (f x)) := by
    ext l m
    rfl
  unfold actualCoordinatePull
  rw [e,mul_sub,sub_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,Matrix.add_apply,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]

theorem actual_coordinatePull_point_congr (A B : Cov2) (f : SpaceTimeModel→SpaceTimeModel)
    (x : SpaceTimeModel) (h : A (f x)=B (f x)) :
    actualCoordinatePull f A x=actualCoordinatePull f B x := by
  unfold actualCoordinatePull
  rw [h]

theorem actual_hodge_point_congr (g A B : Cov2) (x : SpaceTimeModel) (h : A x=B x) :
    hodgeTwo g A x=hodgeTwo g B x := by
  ext i j
  have P (D : Cov2) := Tod4.physicalPointDual_eq_coord g D x 1 i j
  rw [←one_mul (hodgeTwo g A x i j),←P A,h,P B,one_mul]

theorem ActualAffinePhysicalBox.originalCorrected_slots
    (W : ActualAffinePhysicalBox H p) (a b : M→ℝ) (x : SpaceTimeModel) (i j : Ix4) :
    (W.originalCorrected a b x i j).re=
      W.killing x i j-2*(W.readScalar a x*W.pullOriginal H.F x i j+
        W.readScalar b x*hodgeTwo W.metric (W.pullOriginal H.F) x i j) ∧
    (W.originalCorrected a b x i j).im=
      hodgeTwo W.metric W.killing x i j-2*(W.readScalar a x*hodgeTwo W.metric (W.pullOriginal H.F) x i j-
        W.readScalar b x*W.pullOriginal H.F x i j) := by
  have r₂ : (2:ℂ).re=2 := by norm_num
  have i₂ : (2:ℂ).im=0 := by norm_num
  constructor
  · simp only [originalCorrected,subtractComplexField,actualWrittenComplexField,originalMaxwell,
      actualComplexPair,originalPhi,actualScalarPair,Complex.sub_re,Complex.mul_re,Complex.mul_im,
      r₂,i₂,Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring
  · simp only [originalCorrected,subtractComplexField,actualWrittenComplexField,originalMaxwell,
      actualComplexPair,originalPhi,actualScalarPair,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      r₂,i₂,Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring

theorem ActualAffinePhysicalBox.originalCorrected_recovers_unshiftedKilling
    (W : ActualAffinePhysicalBox H p) (a b : M→ℝ) (x : SpaceTimeModel) (i j : Ix4) :
    (W.originalCorrected a b x i j+2*star (W.originalPhi a b x)*W.originalMaxwell x i j).re=
      W.killing x i j := by
  unfold originalCorrected subtractComplexField
  rw [sub_add_cancel]
  rfl

theorem ActualAffinePhysicalBox.originalCorrected_dual
    (W : ActualAffinePhysicalBox H p) (a b : M→ℝ) (x : SpaceTimeModel) (hx : x∈W.dom) :
    IsWrittenSelfDual W.metric (W.originalCorrected a b) x := by
  obtain ⟨J,hJ,hG⟩ := W.metric_frame x hx
  have ksk : (W.killing x).transpose= -W.killing x := by
    ext i j
    change chartPartial (fun z=>writtenStationaryY W.metric z i) x j-
      chartPartial (fun z=>writtenStationaryY W.metric z j) x i=
      -(chartPartial (fun z=>writtenStationaryY W.metric z j) x i-
        chartPartial (fun z=>writtenStationaryY W.metric z i) x j)
    ring
  have K := actual_complexField_selfDual_of_frame W.metric W.killing x J hJ hG ksk
  exact actual_writtenSelfDual_subtract_field W.metric (actualWrittenComplexField W.metric W.killing)
    W.originalMaxwell (fun z=>2*star (W.originalPhi a b z)) x K (W.originalMaxwell_selfDual x hx).2

theorem ActualAffinePhysicalBox.originalCorrected_smooth
    (W : ActualAffinePhysicalBox H p) (a b : M→ℝ)
    (phi : ContDiffOn ℝ ∞ (W.originalPhi a b) W.dom) (i j : Ix4) :
    ContDiffOn ℝ ∞ (fun x=>W.originalCorrected a b x i j) W.dom := by
  have k := actual_complexPair_smooth W.killing (hodgeTwo W.metric W.killing) W.dom
    W.killing_smooth (actual_chart_hodge_smooth_slots W.metric W.killing W.dom
      (W.pull_smooth H.g H.g_smooth) W.killing_smooth W.metric_negative) i j
  have phiC : ContDiffOn ℝ ∞ (fun x=>star (W.originalPhi a b x)) W.dom :=
    Complex.conjCLE.contDiff.comp_contDiffOn phi
  exact k.sub ((contDiffOn_const.mul phiC).mul (W.originalMaxwell_smooth i j))

#print axioms actual_coordinatePull_corrected
#print axioms ActualAffinePhysicalBox.originalCorrected_slots
#print axioms ActualAffinePhysicalBox.originalCorrected_recovers_unshiftedKilling
#print axioms ActualAffinePhysicalBox.originalCorrected_dual
#print axioms ActualAffinePhysicalBox.originalCorrected_smooth
end
end EMClassification.Tod3.ChartCovariance

