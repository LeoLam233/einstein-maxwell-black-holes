import _native_ldh_flux_15.C30RSeatFluxOriginal
import integration_tod3.PairedFluxActualGenuineTestBoundaryPairing
import integration_tod3.PairedFluxActualPhysicalBookSwitch
import integration_tod3.SpinActualPhysicalScalarTransportResidual
import integration_tod3.SpinActualOneSidedPhysicalTransportPrice
import integration_tod3.RestActualLapseStrictGlobal
import integration_tod3.SpinActualSpatialAtlasScalar

/-! C30R §7 global weak comparison. A compactly supported nonnegative test
probes the actual current; no independent integrability, residual measurability,
seam charge, gradient norm or scalar sign is postulated. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Tod4 SpinClifford RestHarmonic SwitchedFlux PairedGeometry SpinEnd SpatialChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false

variable {Q:Type*} [TopologicalSpace Q] {C:ActualSpatialMetricAtlas Q}

/-- Center jets determine full chart smoothness. The comparison chart is
centered at the *point being tested*, not at the other chart's center. -/
theorem smooth_from_own_center (f:Q→ℝ)
    (tr:∀p q,ContDiffOn ℝ ∞ (C.transition p q) (C.spinOverlap p q))
    (jets:∀q,ContDiffAt ℝ ∞ (f ∘ (C.chart q).symm) (C.chart q q)) :
    restActualSpatialWrittenSmooth C f := by
  intro p y hy
  let x:Q:=(C.chart p).symm y
  have same : C.chart p x=y := (C.chart p).right_inv hy
  have here : y∈C.spinOverlap p x := ⟨hy,C.memSource x⟩
  have r : C.transition p x y=C.chart x x := rfl
  have inside : ContDiffAt ℝ ∞ (C.transition p x) y :=
    ((tr p x) y here).contDiffAt ((C.spinOverlap p x).isOpen.mem_nhds here)
  have j : ContDiffAt ℝ ∞ (f ∘ (C.chart x).symm) (C.transition p x y) := r ▸ jets x
  have eq : (f ∘ (C.chart p).symm) =ᶠ[𝓝 y]
      ((f ∘ (C.chart x).symm) ∘ C.transition p x) := by
    filter_upwards [(C.spinOverlap p x).isOpen.mem_nhds here] with z hz
    change f ((C.chart p).symm z)=f ((C.chart x).symm ((C.chart x) ((C.chart p).symm z)))
    rw [(C.chart x).left_inv hz.2]
  exact ((j.comp y inside).congr_of_eventuallyEq eq).contDiffWithinAt

def scalarEnergy (R v w:Q→ℝ) (C:ActualSpatialMetricAtlas Q) (q:Q) : ℝ :=
  let O:=actualZeroSpatialDivergenceField C
  actualPhysicalTransportSquare v O O q+actualPhysicalTransportSquare w O O q+
    R q/2*((v q)^2+(w q)^2)

def scalarBulk {t R:Q→ℝ} {E Z:RestActualSpatialDivergenceField C}
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z) (v w:Q→ℝ) (q:Q) : ℝ :=
  let d:=fun f:Q→ℝ=>actualNativeFrameD (C.metric q) (f∘(C.chart q).symm) (C.chart q q)
  Ractual (G.S q) (G.fE q) (G.X q) (d t) (G.b q) (v q) (w q) (d v) (d w)

theorem scalarEnergy_is_the_original_energy (R v w:Q→ℝ)
    (vs:restActualSpatialWrittenSmooth C v) (ws:restActualSpatialWrittenSmooth C w)
    (sym:∀ p y,y∈(C.chart p).target→(C.metric p y).transpose=C.metric p y)
    (pos:∀ p y,y∈(C.chart p).target→∀ u:Tangent,u≠0→0<spinPhysicalQuadratic (C.metric p y) u) (q:Q) :
    let d:=fun f:Q→ℝ=>actualNativeFrameD (C.metric q) (f∘(C.chart q).symm) (C.chart q q)
    scalarEnergy R v w C q=4*(sq3 (d v)+sq3 (d w))+R q/2*((v q)^2+(w q)^2) := by
  intro d
  let O:=actualZeroSpatialDivergenceField C
  have ys:=(C.chart q).map_source (C.memSource q)
  have sy:∀i j,C.metric q (C.chart q q) i j=C.metric q (C.chart q q) j i := by
    intro i j
    exact congrFun (congrFun (sym q _ ys) j) i
  have z : actualPhysicalTransportNativeEPlus O O q (C.chart q q)=0 := by
    simp [actualPhysicalTransportNativeEPlus,actualPhysicalTransportEPlusVector,O,
      actualZeroSpatialDivergenceField]
  have grad (a:Q→ℝ) (sm:restActualSpatialWrittenSmooth C a) :
      actualPhysicalTransportSquare a O O q=4*sq3 (d a) := by
    have row := actual_physicalTransportSquare_from_native_frame a sm O O q q
      (C.memSource q) sy (pos q _ ys)
    change _=sq3 ((2:ℝ) • d a - a q • actualPhysicalTransportNativeEPlus O O q (C.chart q q)) at row
    rw [row,z,smul_zero,sub_zero,sq3_smul]
    norm_num
  change actualPhysicalTransportSquare v O O q+actualPhysicalTransportSquare w O O q+_=_
  rw [grad v vs,grad w ws]
  ring

variable [MeasurableSpace Q] [BorelSpace Q] [Nonempty Q] [T2Space Q] [SecondCountableTopology Q]
  [NormalSpace Q] [SigmaCompactSpace Q] [LocallyCompactSpace Q]
  [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q]

theorem compact_weak_comparison
    {t R:Q→ℝ} {E Z:RestActualSpatialDivergenceField C}
    (G:ActualUnreflectedPhysicalPairedGeometry t R E Z) (K:Q→M3)
    (point:OriginalScalarComparison G K)
    (sym:∀p y,y∈(C.chart p).target→(C.metric p y).transpose=C.metric p y)
    (pos:∀p y,y∈(C.chart p).target→∀u:Tangent,u≠0→0<spinPhysicalQuadratic (C.metric p y) u)
    (smooth:∀p q,ContDiffOn ℝ ∞ (C.transition p q) (C.spinOverlap p q))
    (compatible:∀χ:Q→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ χ → restActualSpatialWrittenSmooth C χ)
    (ts:restActualSpatialWrittenSmooth C t)
    (v w:Q→ℝ) (vs:restActualSpatialWrittenSmooth C v) (ws:restActualSpatialWrittenSmooth C w)
    (pair:∀q,0<(v q)^2+(w q)^2)
    (χ:Q→ℝ) (χs:restActualSpatialWrittenSmooth C χ) (χK:HasCompactSupport χ) (χn:∀q,0≤χ q) :
    ∃ W:ActualWrittenSwitchedField C,
      (∀p y,W.left p y=((v∘(C.chart p).symm) y)^2-((w∘(C.chart p).symm) y)^2 ∧
        W.right p y=t ((C.chart p).symm y)*((v ((C.chart p).symm y))^2+(w ((C.chart p).symm y))^2) ∧
        ∀i,W.E p y i=2*E.vector p y i ∧ W.J p y i=
          -((v ((C.chart p).symm y))^2+(w ((C.chart p).symm y))^2)*Z.vector p y i) ∧
      Integrable (fun q=>χ q*scalarEnergy R v w C q) C.volume ∧
      Integrable (W.cutoffDerivativePairing χ) C.volume ∧
      Integrable (fun q=>χ q*scalarBulk G v w q) C.volume ∧
      (∫ q,χ q*scalarEnergy R v w C q ∂C.volume)+(∫ q,W.cutoffDerivativePairing χ q ∂C.volume)=
        ∫ q,χ q*scalarBulk G v w q ∂C.volume ∧
      0≤(∫ q,χ q*scalarBulk G v w q ∂C.volume) ∧
      ((∫ q,χ q*scalarBulk G v w q ∂C.volume)=0 ↔
        ∀ᵐ q ∂C.volume,χ q≠0 →
          K q=0 ∧ (G.S q).E₁=0 ∧ (G.S q).B₁=0 ∧ (G.S q).c=0 ∧
          (let d:=fun f:Q→ℝ=>actualNativeFrameD (C.metric q) (f∘(C.chart q).symm) (C.chart q q)
           if (G.S q).t*((v q)^2+(w q)^2)≤(v q)^2-(w q)^2 then
             (2:ℝ) • d v=v q • G.fE q ∧ (2:ℝ) • d w=w q • (-G.fE q)
           else G.fE q=0 ∧ d v=0 ∧ d w=0)) := by
  classical
  let O:=actualZeroSpatialDivergenceField C
  have tr (p q x:Q) (hx:x∈(C.chart p).source∩(C.chart q).source) :
      ContDiffAt ℝ 2 (C.transition p q) (C.chart p x) := by
    have hit : C.chart p x∈C.spinOverlap p q := by
      refine ⟨(C.chart p).map_source hx.1,?_⟩
      change (C.chart p).symm (C.chart p x)∈(C.chart q).source
      rw [(C.chart p).left_inv hx.1]
      exact hx.2
    exact (((smooth p q) _ hit).contDiffAt ((C.spinOverlap p q).isOpen.mem_nhds hit)).of_le (by simp)
  let W:=actualPairedWrittenPhysicalSwitch v w t vs ws ts E Z sym tr
  have vc:=rest_mass_actual_written_lapse_continuous C v vs
  have wc:=rest_mass_actual_written_lapse_continuous C w ws
  have χc:=rest_mass_actual_written_lapse_continuous C χ χs
  have Rc : Continuous R := by
    have same : R=actualSpatialAtlasScalarCurvature C := funext G.curvature
    rw [same]
    exact (actual_spatial_atlas_scalar_production C smooth sym pos).1
  have energyC : Continuous (scalarEnergy R v w C) :=
    ((actual_physicalTransportSquare_continuous v vs O O).add
      (actual_physicalTransportSquare_continuous w ws O O)).add
      ((Rc.div_const 2).mul ((vc.pow 2).add (wc.pow 2)))
  let _ : IsLocallyFiniteMeasure C.volume := C.volume_locallyFinite
  have enI : Integrable (fun x=>χ x*scalarEnergy R v w C x) C.volume :=
    (χc.mul energyC).integrable_of_hasCompactSupport χK.mul_right
  obtain ⟨wi,wo⟩ := W.actual_global_physical_compact_switch_test compatible χ χs χK pos
  have jI := W.actual_cutoffDerivativePairing_integrable χ χs χK
  have row (x:Q) : scalarEnergy R v w C x=W.readIntrinsic x+scalarBulk G v w x := by
    rw [scalarEnergy_is_the_original_energy R v w vs ws sym pos]
    have den := actual_paired_physical_switch_reads_original_book v w t vs ws ts E Z sym tr
      x x (C.memSource x) (G.S x) (G.fE x) (G.X x) (G.b x) (G.threshold x) (G.electric x) (G.rotation x)
    change W.readIntrinsic x=_ at den
    rw [den]
    exact (point v w x (pair x)).1
  have eq (x:Q) : χ x*scalarEnergy R v w C x+W.cutoffDerivativePairing χ x-W.physicalWeightedAt χ x=
      χ x*scalarBulk G v w x := by
    change χ x*_+W.cutoffDerivativePairing χ x-(χ x*W.readIntrinsic x+W.cutoffDerivativePairing χ x)=_
    rw [row]
    ring
  have bi:=((enI.add jI).sub wi).congr (ae_of_all _ eq)
  have ie : (∫ x,χ x*scalarEnergy R v w C x ∂C.volume)+(∫ x,W.cutoffDerivativePairing χ x ∂C.volume)=
      ∫ x,χ x*scalarBulk G v w x ∂C.volume := by
    rw [←integral_add enI jI]
    have a := integral_congr_ae (μ:=C.volume) (ae_of_all _ eq)
    have ei : Integrable (fun x=>χ x*scalarEnergy R v w C x+W.cutoffDerivativePairing χ x) C.volume := enI.add jI
    rw [integral_sub ei wi,wo,sub_zero] at a
    exact a
  have nn (x:Q) : 0≤χ x*scalarBulk G v w x := mul_nonneg (χn x) (point v w x (pair x)).2.1
  refine ⟨W,(fun p y=>⟨rfl,rfl,fun i=>⟨rfl,rfl⟩⟩),enI,jI,bi,ie,integral_nonneg nn,?_⟩
  rw [integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ nn) bi]
  constructor
  · intro a
    filter_upwards [a] with x h
    intro ne
    exact (point v w x (pair x)).2.2.2.2.mp ((mul_eq_zero.mp h).resolve_left ne)
  · intro a
    filter_upwards [a] with x h
    by_cases z:χ x=0
    · exact mul_eq_zero_of_left z _
    · exact mul_eq_zero_of_right _ ((point v w x (pair x)).2.2.2.2.mpr (h z))

#print axioms smooth_from_own_center
#print axioms scalarEnergy_is_the_original_energy
#print axioms compact_weak_comparison
end
end EMClassification.Tod3.C30RSeatFlux
