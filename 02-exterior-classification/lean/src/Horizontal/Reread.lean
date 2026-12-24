import C30RSeatHorizontalGauge
import C30RSeatHorizontalStationary
import integration_tod3.StationaryActualCovectorPull

namespace EMClassification.Tod3.ChartCovariance
open Set Filter Function StationaryRicci StationaryTransform StationaryPrimitive Tod4
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section

private theorem c30rCoordinatePull_comp (f g : SpaceTimeModel→SpaceTimeModel) (B : Cov2)
    (x : SpaceTimeModel) (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) :
    actualCoordinatePull g (actualCoordinatePull f B) x=actualCoordinatePull (f ∘ g) B x := by
  have chain : actualChartJacobian (f ∘ g) x=actualChartJacobian f (g x)*actualChartJacobian g x :=
    actual_chartJacobian_comp f g x hf hg
  simp only [actualCoordinatePull,Function.comp_apply,chain,Matrix.transpose_mul,Matrix.mul_assoc]

private theorem c30rCoordinatePull_germ (f g : SpaceTimeModel→SpaceTimeModel) (B : Cov2)
    (x : SpaceTimeModel) (h : f=ᶠ[𝓝 x]g) : actualCoordinatePull f B x=actualCoordinatePull g B x := by
  have J : actualChartJacobian f x=actualChartJacobian g x := by
    ext i j
    change fderiv ℝ (fun z=>f z i) x (eAxis j)=fderiv ℝ (fun z=>g z i) x (eAxis j)
    have he : (fun z=>f z i)=ᶠ[𝓝 x](fun z=>g z i) := h.mono (fun y e=>congrArg (fun v : SpaceTimeModel=>v i) e)
    rw [he.fderiv_eq]
  simp only [actualCoordinatePull,J,h.eq_of_nhds]

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p q : H.outside}

/-- Any two original tensor readings on a common physical change of
chart are related by the Jacobian that was actually differentiated.
Neither stationarity nor a field equation is assumed for this lemma. -/
theorem c30rRereadSameOriginalTensor
    (W : ActualAffinePhysicalBox H p) (V : ActualAffinePhysicalBox H q)
    (B : MetricField M) (f : SpaceTimeModel→SpaceTimeModel)
    (z : SpaceTimeModel) (hz : z∈W.dom) (vz : f z∈V.dom) (df : DifferentiableAt ℝ f z)
    (read : ∀ᶠ y in 𝓝 z,W.read y=V.read (f y)) :
    W.pullOriginal B z=actualCoordinatePull f (V.pullOriginal B) z := by
  let e := extChartAt STModel p.val
  let k := extChartAt STModel q.val
  let h := k ∘ e.symm
  let y := (W.read z).val
  have P := W.physical z hz
  have proj : W.read=ᶠ[𝓝 z](V.read ∘ f) := read
  have same : W.read z=V.read (f z) := proj.eq_of_nhds
  have Q : y∈k.source := by change (W.read z).val∈_; rw [same]; exact V.physical (f z) vz
  have wD := ((W.coordinates_smooth z hz).contDiffAt (W.dom_open.mem_nhds hz)).differentiableAt (by simp)
  have vD := ((V.coordinates_smooth (f z) vz).contDiffAt (V.dom_open.mem_nhds vz)).differentiableAt (by simp)
  have hD : DifferentiableAt ℝ h (W.coordinates z) :=
    (actualTransition_contDiffAt_two P Q).differentiableAt (by decide)
  have WN := W.dom_open.mem_nhds hz
  have ger : h ∘ W.coordinates=ᶠ[𝓝 z]V.coordinates ∘ f := by
    filter_upwards [read,WN] with t st ht
    change k (e.symm (e (W.read t).val))=k (V.read (f t)).val
    rw [e.left_inv (W.physical t ht),st]
  calc
    W.pullOriginal B z = actualCoordinatePull W.coordinates (actualCoordinatePull h (coordTensor B q.val)) z := by
      exact actual_coordinatePull_point_congr _ _ W.coordinates z (actual_writtenTensor_pull_on_overlap B P Q).eq_of_nhds
    _ = actualCoordinatePull (h ∘ W.coordinates) (coordTensor B q.val) z := c30rCoordinatePull_comp _ _ _ _ hD wD
    _ = actualCoordinatePull (V.coordinates ∘ f) (coordTensor B q.val) z := c30rCoordinatePull_germ _ _ _ _ ger
    _ = _ := (c30rCoordinatePull_comp _ _ _ _ vD df).symm

/-- Curl and clock-control descend from the physical foreign primitive
after the actual transition, before choosing any time gauge. -/
theorem c30rRereadPrimitive
    (W : ActualAffinePhysicalBox H p) (V : ActualAffinePhysicalBox H q)
    (Q : ActualNormalizedErnstPotentials H)
    (WO : ∀ x∈W.dom,0<Q.o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det)
    (VO : ∀ x∈V.dom,0<Q.o.sign q.val (V.coordinates x)*(actualChartJacobian V.coordinates x).det)
    (f : SpaceTimeModel→SpaceTimeModel) (U : Set SpaceTimeModel) (uo : IsOpen U)
    (WW : U⊆W.dom) (VV : MapsTo f U V.dom) (fS : ContDiffOn ℝ ∞ f U)
    (read : ∀ y∈U,V.read (f y)=W.read y)
    (clock : ∀ y∈U,fderiv ℝ f y (eAxis 0)=eAxis 0)
    (s : ℝ) (v : SpaceTimeModel→V4) (vs : ∀ i,ContDiffOn ℝ ∞ (fun x=>v x i) V.dom)
    (vn : ∀ y∈V.dom,v y 0=1-actualPhysicalD H Q.a Q.b Q.ψ s (V.read y).val)
    (vc : ∀ y∈V.dom,∀ i j,realExteriorChart v y i j=V.pullOriginal (actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s) y i j) :
    let ν := fun y i=>sectionPullOne f (fun z=>c30rGaugeOne (v z)) y (eAxis i)
    (∀ i,ContDiffOn ℝ ∞ (fun y=>ν y i) U) ∧
    (∀ y∈U,ν y 0=1-actualPhysicalD H Q.a Q.b Q.ψ s (W.read y).val) ∧
    ∀ y∈U,∀ i j,realExteriorChart ν y i j=
      (registeredPrimitiveTheta (originalU (W.originalErnst Q.a Q.b Q.ψ)) (W.originalCorrected Q.a Q.b) s y i j).re := by
  intro ν
  let A := fun z=>c30rGaugeOne (v z)
  have AS : ContDiffOn ℝ ∞ A V.dom := by
    unfold A c30rGaugeOne
    exact ContDiffOn.sum (fun i _=>(vs i).smul contDiffOn_const)
  have RJ : ContDiffOn ℝ ∞ (fderiv ℝ f) U := fS.fderiv_of_isOpen uo (by simp)
  have PAR : ContDiffOn ℝ ∞ (fun y=>(A (f y)).comp (fderiv ℝ f y)) U := (AS.comp fS VV).clm_comp RJ
  refine ⟨fun i=>PAR.clm_apply contDiffOn_const,?_,?_⟩
  · intro y hy
    change c30rGaugeOne (v (f y)) (fderiv ℝ f y (eAxis 0))=_
    rw [clock y hy,c30rGaugeOne_axis,vn (f y) (VV hy),read y hy]
  intro y hy i j
  have T := actual_exterior_covector_chart_pull A f y
    (((fS y hy).contDiffAt (uo.mem_nhds hy)).of_le (by simp))
    (((AS (f y) (VV hy)).contDiffAt (V.dom_open.mem_nhds (VV hy))).differentiableAt (by simp)) i j
  have N : (fun y l=>A y (eAxis l))=v := by funext t b; exact c30rGaugeOne_axis _ b
  rw [N] at T
  let Θ := actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s
  have Cr : writtenZetaExterior v (f y)=V.pullOriginal Θ (f y) := by
    ext a b; exact vc (f y) (VV hy) a b
  have Tr := c30rRereadSameOriginalTensor W V Θ f y (WW hy) (VV hy)
    (((fS y hy).contDiffAt (uo.mem_nhds hy)).differentiableAt (by simp))
    (by filter_upwards [uo.mem_nhds hy] with z hz; exact (read z hz).symm)
  have T' : realExteriorChart ν y i j=actualCoordinatePull f (writtenZetaExterior v) y i j := T
  rw [T',actual_coordinatePull_point_congr _ _ f y Cr,←Tr]
  exact W.physicalTheta_reads_registered Q.o WO Q.a Q.b Q.ψ s y (WW hy) i j

#print axioms c30rRereadSameOriginalTensor
#print axioms c30rRereadPrimitive
end
end EMClassification.Tod3.ChartCovariance
