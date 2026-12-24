import integration_tod3.StationaryActualBoxComplexForms
import integration_tod3.StationaryActualBoxPotentials

/-! Produce the §5 original complex Maxwell field and potential from
the same true oriented chart and the original global real potentials. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform StationaryPrimitive
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p : H.outside}

def actualScalarPair (a b : SpaceTimeModel→ℝ) (x : SpaceTimeModel) : ℂ :=
  ⟨a x,b x⟩

theorem actual_scalarPair_smooth (a b : SpaceTimeModel→ℝ) (V : Set SpaceTimeModel)
    (ha : ContDiffOn ℝ ∞ a V) (hb : ContDiffOn ℝ ∞ b V) :
    ContDiffOn ℝ ∞ (actualScalarPair a b) V := by
  have A : ContDiffOn ℝ ∞ (fun x=>(a x:ℂ)) V := Complex.ofRealCLM.contDiff.comp_contDiffOn ha
  have B : ContDiffOn ℝ ∞ (fun x=>(b x:ℂ)) V := Complex.ofRealCLM.contDiff.comp_contDiffOn hb
  have eq : actualScalarPair a b=(fun x=>(a x:ℂ)+Complex.I*(b x:ℂ)) := by
    funext x
    apply Complex.ext <;> simp [actualScalarPair,Complex.mul_re,Complex.mul_im]
  rw [eq]
  exact A.add (contDiffOn_const.mul B)

theorem actual_complex_pair_clock_contract (F G : Cov2) (a b : SpaceTimeModel→ℝ)
    (x : SpaceTimeModel) (d : DifferentiableAt ℝ (actualScalarPair a b) x)
    (ha : ∀ i,chartPartial a x i=F x 0 i) (hb : ∀ i,chartPartial b x i=G x 0 i) :
    iTwo (realToComplexSlot stationTime) (actualComplexPair F G x)=
      chartPotentialOne (actualScalarPair a b) x := by
  funext i
  have h0 : iTwo (realToComplexSlot stationTime) (actualComplexPair F G x) i=
      actualComplexPair F G x 0 i := by
    simp [iTwo,realToComplexSlot,stationTime,Fin.sum_univ_succ]
  rw [h0]
  apply Complex.ext
  · change F x 0 i=(dSlot (actualScalarPair a b) x i).re
    rw [←actual_re_chartPartial _ x i d]
    exact (ha i).symm
  · change G x 0 i=(dSlot (actualScalarPair a b) x i).im
    rw [←actual_im_chartPartial _ x i d]
    exact (hb i).symm

def ActualAffinePhysicalBox.originalMaxwell (W : ActualAffinePhysicalBox H p) : SpaceTimeModel→Two :=
  actualWrittenComplexField W.metric (W.pullOriginal H.F)
def ActualAffinePhysicalBox.originalPhi (W : ActualAffinePhysicalBox H p) (a b : M→ℝ) : SpaceTimeModel→ℂ :=
  actualScalarPair (W.readScalar a) (W.readScalar b)

theorem ActualAffinePhysicalBox.originalMaxwell_smooth
    (W : ActualAffinePhysicalBox H p) (i j : Ix4) :
    ContDiffOn ℝ ∞ (fun x=>W.originalMaxwell x i j) W.dom :=
  actual_complexPair_smooth _ _ _
    (W.pull_smooth H.F H.F_smooth)
    (actual_chart_hodge_smooth_slots W.metric (W.pullOriginal H.F) W.dom
      (W.pull_smooth H.g H.g_smooth) (W.pull_smooth H.F H.F_smooth) W.metric_negative) i j

theorem ActualAffinePhysicalBox.originalMaxwell_selfDual
    (W : ActualAffinePhysicalBox H p) (x : SpaceTimeModel) (hx : x∈W.dom) :
    skew (W.originalMaxwell x) ∧ IsWrittenSelfDual W.metric W.originalMaxwell x := by
  have fAlt : (W.pullOriginal H.F x).transpose= -W.pullOriginal H.F x :=
    actual_coordinatePull_alt (coordTensor H.F p.val) W.coordinates x
      (original_written_alternating H.F H.F_alt p.val (W.coordinates x))
  obtain ⟨J,hJ,hMet⟩ := W.metric_frame x hx
  exact ⟨actual_complexPair_skew _ _ x fAlt (actual_hodge_chartMatrix_skew W.metric _ x),
    actual_complexField_selfDual_of_frame W.metric (W.pullOriginal H.F) x J hJ hMet fAlt⟩

theorem ActualAffinePhysicalBox.originalMaxwell_closed (W : ActualAffinePhysicalBox H p)
    (o : ActualOrientationOn H.outside)
    (orient : ∀ x∈W.dom,0<o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det)
    (x : SpaceTimeModel) (hx : x∈W.dom) :
    dTwo (dChartTwo W.originalMaxwell x)=0 := by
  have em := W.einsteinMaxwell o orient x hx
  exact actual_closed_of_real_imaginary_closed W.originalMaxwell x (fun i j=>
    ((W.originalMaxwell_smooth i j x hx).contDiffAt (W.dom_open.mem_nhds hx)).differentiableAt (by simp))
    em.2.1 em.2.2

theorem ActualAffinePhysicalBox.originalPhi_connected
    (W : ActualAffinePhysicalBox H p) (o : ActualOrientationOn H.outside)
    (orient : ∀ x∈W.dom,0<o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det)
    (a b : M→ℝ)
    (ha : ∀ x∈H.outside,HasMFDerivAt STModel RModel a x (H.F x (H.T x)))
    (hb : ∀ x∈H.outside,HasMFDerivAt STModel RModel b x (Tod4.actualOrientedDual o H.g H.F x (H.T x))) :
    ContDiffOn ℝ ∞ (W.originalPhi a b) W.dom ∧
      ∀ x∈W.dom,iTwo (realToComplexSlot stationTime) (W.originalMaxwell x)=chartPotentialOne (W.originalPhi a b) x := by
  let B := Tod4.actualOrientedDual o H.g H.F
  have sa := W.scalar_derivative_reads a H.F ha
  have sb := W.scalar_derivative_reads b B hb
  have aD : ContDiffOn ℝ ∞ (W.readScalar a) W.dom :=
    actual_chart_scalar_smooth_from_partial _ W.dom W.dom_open (fun x hx=>(sa x hx).1)
      (fun i=>(W.pull_smooth H.F H.F_smooth 0 i).congr (fun y hy=>(sa y hy).2 i))
  have hgs := actual_chart_hodge_smooth_slots W.metric (W.pullOriginal H.F) W.dom
    (W.pull_smooth H.g H.g_smooth) (W.pull_smooth H.F H.F_smooth) W.metric_negative
  have bDer (x : SpaceTimeModel) (hx : x∈W.dom) (i : Ix4) :
      chartPartial (W.readScalar b) x i=hodgeTwo W.metric (W.pullOriginal H.F) x 0 i :=
    ((sb x hx).2 i).trans (W.actual_dual_in_chart o orient H.F x hx 0 i).symm
  have bD : ContDiffOn ℝ ∞ (W.readScalar b) W.dom :=
    actual_chart_scalar_smooth_from_partial _ W.dom W.dom_open (fun x hx=>(sb x hx).1)
      (fun i=>(hgs 0 i).congr (fun y hy=>bDer y hy i))
  have mm := actual_scalarPair_smooth (W.readScalar a) (W.readScalar b) W.dom aD bD
  refine ⟨mm,?_⟩
  intro x hx
  exact actual_complex_pair_clock_contract (W.pullOriginal H.F) (hodgeTwo W.metric (W.pullOriginal H.F))
    (W.readScalar a) (W.readScalar b) x
    (((mm x hx).contDiffAt (W.dom_open.mem_nhds hx)).differentiableAt (by simp))
    (fun i=>(sa x hx).2 i) (bDer x hx)

#print axioms ActualAffinePhysicalBox.originalMaxwell_selfDual
#print axioms ActualAffinePhysicalBox.originalMaxwell_closed
#print axioms ActualAffinePhysicalBox.originalPhi_connected
end
end EMClassification.Tod3.ChartCovariance

