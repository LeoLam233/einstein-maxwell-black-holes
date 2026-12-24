import integration_tod3.StationaryActualGlobalThetaJet
import integration_tod3.StationaryActualCoordinateThreeInjective
import integration_tod3.StationaryActualFullyNormalizedErnst
import integration_tod3.StationaryActualThetaFromOriginal

/-! The actual global Theta is closed in every original chart,
including where chi vanishes. This closure is before any global
primitive or period claim. The time contraction has the exact
normalized scalar D read on each actual stationary box. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform Tod4
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem actual_writtenTensor_pull_on_overlap (B : MetricField M) {p q y : M}
    (hp : y∈(extChartAt STModel p).source) (hq : y∈(extChartAt STModel q).source) :
    let e := extChartAt STModel p
    let f := extChartAt STModel q
    coordTensor B p =ᶠ[𝓝 (e y)] actualCoordinatePull (f ∘ e.symm) (coordTensor B q) := by
  let e := extChartAt STModel p
  let f := extChartAt STModel q
  let D := e.target ∩ e.symm ⁻¹' f.source
  have Dopen : IsOpen D := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) (isOpen_extChartAt_source q)
  have yD : e y∈D := ⟨e.map_source hp,by change e.symm (e y)∈f.source; rwa [e.left_inv hp]⟩
  have ee : ∀ᶠ z in 𝓝 (e y),z∈D := Dopen.mem_nhds yD
  filter_upwards [ee] with z hz
  let w := e.symm z
  have wp : w∈e.source := e.map_target hz.1
  have wq : w∈f.source := hz.2
  have read : e w=z := e.right_inv hz.1
  have hd : DifferentiableAt ℝ (f ∘ e.symm) z := by
    have h := actualTransition_contDiffAt_two wp wq
    change ContDiffAt ℝ 2 (f ∘ e.symm) (e w) at h
    rw [read] at h
    exact h.differentiableAt (by decide)
  have J : actualChartJacobian (f ∘ e.symm) z=fluxTransferMatrix (actualTransitionJacobian p q w) := by
    ext a b
    rw [actual_axis_jacobian (f ∘ e.symm) z hd,fluxTransferMatrix_apply]
    change _=(fderiv ℝ (f ∘ e.symm) (e w) (eAxis b)) a
    rw [read]
  have T := actualTensor_transition_matrix B wp wq
  change coordTensor B p (e w)=((fluxTransferMatrix (actualTransitionJacobian p q w)).transpose)*
    coordTensor B q (f w)*fluxTransferMatrix (actualTransitionJacobian p q w) at T
  change coordTensor B p z=actualCoordinatePull (f ∘ e.symm) (coordTensor B q) z
  unfold actualCoordinatePull
  rw [J]
  rwa [read] at T

theorem ActualNormalizedErnstPotentials.local_theta_properties
    {H : ClassificationInput (M:=M) (S:=S)} (Q : ActualNormalizedErnstPotentials H) (p : H.outside)
    (W : ActualAffinePhysicalBox H p)
    (orient : ∀ x∈W.dom,0<Q.o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det)
    (C : ActualOriginalRotationChart W.dom W.metric (W.originalErnst Q.a Q.b Q.ψ)
      (W.originalPhi Q.a Q.b) W.originalMaxwell (W.originalCorrected Q.a Q.b))
    (s : ℝ) (x : SpaceTimeModel) (hx : x∈W.dom) :
    let Θ := actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s
    let D := fun y=>Complex.normSq (registeredPrimitiveChi (originalU (W.originalErnst Q.a Q.b Q.ψ)) s y)
    (∀ i j k,exteriorDerivative (W.pullOriginal Θ) x i j k=0) ∧
      (∀ i,W.pullOriginal Θ x 0 i=chartPartial D x i) := by
  let Hc := W.originalCorrected Q.a Q.b
  let E := W.originalErnst Q.a Q.b Q.ψ
  let Θ := actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s
  let G := realThetaProduction E Hc s
  have loc : ∀ᶠ y in 𝓝 x,y∈W.dom := W.dom_open.mem_nhds hx
  obtain ⟨J,hJ,hM⟩ := C.ernst.frame x hx
  have data := actual_fixed_chart_theta_from_Ernst W.metric E Hc s x J hJ hM
    (((C.ernst.ernstSmooth x hx).contDiffAt loc).differentiableAt (by simp))
    (fun i j=>(((C.ernst.Hsmooth i j x hx).contDiffAt loc).differentiableAt (by simp)))
    (C.ernst.Hskew x hx) (C.ernst.Hdual x hx) (C.ernst.Hclosed x hx) (C.ernst.Hcontract x hx)
  have read (y : SpaceTimeModel) (hy : y∈W.dom) (i j : Ix4) :
      W.pullOriginal Θ y i j=G y i j :=
    W.physicalTheta_reads_registered Q.o orient Q.a Q.b Q.ψ s y hy i j
  have partialE (i j k : Ix4) :
      chartPartial (fun y=>W.pullOriginal Θ y i j) x k=chartPartial (fun y=>G y i j) x k := by
    have eq : (fun y=>W.pullOriginal Θ y i j)=ᶠ[𝓝 x] (fun y=>G y i j) := loc.mono (fun y hy=>read y hy i j)
    unfold chartPartial
    rw [eq.fderiv_eq]
  refine ⟨?_,fun i=>(read x hx 0 i).trans (data.2.2.1 i)⟩
  intro i j k
  have eq : exteriorDerivative (W.pullOriginal Θ) x i j k=exteriorDerivative G x i j k := by
    unfold exteriorDerivative
    rw [partialE,partialE,partialE]
  exact eq.trans (data.2.1 i j k)

theorem ActualNormalizedErnstPotentials.physicalTheta_closed_center
    {H : ClassificationInput (M:=M) (S:=S)} (Q : ActualNormalizedErnstPotentials H)
    (p : H.outside) (s : ℝ) (i j k : Ix4) :
    let B := coordTensor (actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s) p.val
    exteriorDerivative B (extChartAt STModel p.val p.val) i j k=0 := by
  obtain ⟨W,orient,C,_⟩ := Q.local_physical_action p
  let y := actualAxisRepack.symm (0,W.q)
  have hy : y∈W.dom := (actual_affineTimeCell_geometry W.q W.radius W.radius_pos).2.2.1
  let B := coordTensor (actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s) p.val
  have dz := W.chart_original_domain hy
  have hD := actual_oldPhysicalTheta_metricJet H Q.o Q.a Q.b Q.ψ s p.val _ dz.1 dz.2
    Q.aDeriv Q.bDeriv Q.twistDeriv
  have hAlt := actual_oldPhysicalTheta_alt H Q.o Q.a Q.b Q.ψ s p.val _ dz.1 dz.2 Q.aDeriv Q.bDeriv
  have fc : ContDiffAt ℝ 2 W.coordinates y :=
    ((W.coordinates_smooth y hy).contDiffAt (W.dom_open.mem_nhds hy)).of_le (by simp)
  have Th : ∀ i j k,exteriorDerivative B (W.coordinates y) i j k=0 :=
    actual_exteriorClosure_reflected_by_coordinate_pull B W.coordinates y fc hD hAlt (W.unit y hy)
      (Q.local_theta_properties p W orient C s y hy).1
  have eq : W.coordinates y=extChartAt STModel p.val p.val := by
    unfold ActualAffinePhysicalBox.coordinates
    rw [W.center]
  change exteriorDerivative B (extChartAt STModel p.val p.val) i j k=0
  rw [←eq]
  exact Th i j k

theorem ActualNormalizedErnstPotentials.physicalTheta_closed_in_original_charts
    {H : ClassificationInput (M:=M) (S:=S)} (Q : ActualNormalizedErnstPotentials H)
    (s : ℝ) (p : M) (z : SpaceTimeModel) (hz : z∈(extChartAt STModel p).target)
    (hd : (extChartAt STModel p).symm z∈H.outside) (i j k : Ix4) :
    exteriorDerivative (coordTensor (actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s) p) z i j k=0 := by
  let e := extChartAt STModel p
  let q : M := e.symm z
  let f := extChartAt STModel q
  let P := f ∘ e.symm
  let B := actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s
  have hp : q∈e.source := e.map_target hz
  have hq : q∈f.source := mem_extChartAt_source q
  have ez : e q=z := e.right_inv hz
  have fd := actualTransition_contDiffAt_two hp hq
  change ContDiffAt ℝ 2 P (e q) at fd
  rw [ez] at fd
  have loc := actual_writtenTensor_pull_on_overlap B hp hq
  change coordTensor B p =ᶠ[𝓝 (e q)] actualCoordinatePull P (coordTensor B q) at loc
  rw [ez] at loc
  let q₀ : H.outside := ⟨q,hd⟩
  have zf : P z=f q := rfl
  have phys : f.symm (P z)∈H.outside := by rw [zf,f.left_inv hq]; exact hd
  have tg : P z∈f.target := by rw [zf]; exact f.map_source hq
  exact actual_closed_pull_coordinate_germ (coordTensor B p) (coordTensor B q) P z fd
    (actual_oldPhysicalTheta_metricJet H Q.o Q.a Q.b Q.ψ s q (P z) tg phys Q.aDeriv Q.bDeriv Q.twistDeriv)
    (actual_oldPhysicalTheta_alt H Q.o Q.a Q.b Q.ψ s q (P z) tg phys Q.aDeriv Q.bDeriv) loc
    (fun a b c=>by rw [zf]; exact Q.physicalTheta_closed_center q₀ s a b c) i j k

#print axioms actual_writtenTensor_pull_on_overlap
#print axioms ActualNormalizedErnstPotentials.local_theta_properties
#print axioms ActualNormalizedErnstPotentials.physicalTheta_closed_in_original_charts
end
end EMClassification.Tod3.ChartCovariance

