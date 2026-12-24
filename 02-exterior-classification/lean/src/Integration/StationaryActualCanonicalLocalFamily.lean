import integration_tod3.StationaryActualErnstPrimitiveBox
import integration_tod3.StationaryActualRegisteredMaxwellBoth
import integration_tod3.StationaryActualRotationPointGeometry
import integration_tod3.StationaryActualMovedKillingRead
import integration_tod3.StationaryActualCurvFieldPhysical
import integration_tod3.StationaryActualCanonicalAngularMaxwell

/-! Readable input and output of the actual canonical C30R
local transformation. All metric and electromagnetic reads are
the same true chart fields. The canonical primitive is created
by two genuine Poincaré solves (including at χ=0). -/
namespace EMClassification.Tod3.StationaryTransform
open Set Filter StationaryRicci Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

structure ActualOriginalRotationChart (Ω : Set SpaceTimeModel) (g : Cov2)
    (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two) : Prop where
  ernst : ActualErnstPrimitiveBox Ω g E H
  gSmooth : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) Ω
  gStationary : ∀ i j,translationInvariantOn (eAxis 0) (fun y=>g y i j) Ω
  gSymm : ∀ y,(g y).transpose=g y
  gNeg : ∀ y∈Ω,(g y).det<0
  phiSmooth : ContDiffOn ℝ ∞ Φ Ω
  FSmooth : ∀ i j,ContDiffOn ℝ ∞ (fun y=>F y i j) Ω
  Fskew : ∀ y∈Ω,skew (F y)
  Fdual : ∀ y∈Ω,IsWrittenSelfDual g F y
  Fclosed : ∀ y∈Ω,dTwo (dChartTwo F y)=0
  Fcontract : ∀ y∈Ω,iTwo (realToComplexSlot stationTime) (F y)=chartPotentialOne Φ y
  fErnst : ∀ y∈Ω,stationaryNorm (g y) stationTime=1-2*(originalU E y).re+Complex.normSq (Φ y)
  correctedKilling : ∀ y∈Ω,∀ i j,(H y i j+2*star (Φ y)*F y i j).re=
    writtenZetaExterior (writtenStationaryY g) y i j
  Einstein : ∀ y∈Ω,∀ i j,ricci g y i j=2*emStress g (readRealTwo F) y i j

structure CanonicalRotationPrimitive (Ω : Set SpaceTimeModel) (U : SpaceTimeModel→ℂ)
    (H : SpaceTimeModel→Two) where
  zero : SpaceTimeModel→V4
  half : SpaceTimeModel→V4
  zeroSmooth : ∀ i,ContDiffOn ℝ ∞ (fun y=>zero y i) Ω
  halfSmooth : ∀ i,ContDiffOn ℝ ∞ (fun y=>half y i) Ω
  stationary : ∀ s i,translationInvariantOn (eAxis 0) (fun y=>registeredPrimitive zero half y s i) Ω
  normal : ∀ y∈Ω,∀ s,registeredPrimitive zero half y s 0=1-(registeredAngleDenPoly U).eval y s
  curl : ∀ y∈Ω,∀ s,dOne (dChartOne (fun z=>realToComplexSlot (registeredPrimitive zero half z s)) y)=
      registeredPrimitiveTheta U H s y

def CanonicalRotationPrimitive.parameter {Ω : Set SpaceTimeModel} {U : SpaceTimeModel→ℂ} {H : SpaceTimeModel→Two}
    (W : CanonicalRotationPrimitive Ω U H) := registeredPrimitive W.zero W.half

def CanonicalRotationPrimitive.angle {Ω : Set SpaceTimeModel} {U : SpaceTimeModel→ℂ} {H : SpaceTimeModel→Two}
    (W : CanonicalRotationPrimitive Ω U H) := registeredParamAnglePrimitive W.parameter

theorem actual_create_canonical_primitive
    (Ω : Set SpaceTimeModel) (g : Cov2) (E : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two)
    (P : ActualErnstPrimitiveBox Ω g E H) :
    Nonempty (CanonicalRotationPrimitive Ω (originalU E) H) := by
  obtain ⟨p,q,ph,qh,hs,hn,hc⟩ := actual_primitive_box_normalized_family Ω g E H P
  exact ⟨⟨p,q,ph,qh,hs,hn,hc⟩⟩

theorem actual_canonical_primitive_reads
    (Ω : Set SpaceTimeModel) (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two)
    (hΩ : IsOpen Ω)
    (W : CanonicalRotationPrimitive Ω U H) (x : SpaceTimeModel) (hx : x∈Ω) :
    (∀ t,W.angle t x 0=1-registeredAngleD U t x) ∧
    W.angle 0 x=0 ∧
    (∀ t i,DifferentiableAt ℝ (fun y=>W.angle t y i) x) ∧
    (∀ t i,DifferentiableAt ℝ (fun u=>W.angle u x i) t) ∧
    (∀ t,dOne (dChartOne (fun y=>realToComplexSlot (W.angle t y)) x)=
      registeredPrimitiveTheta U H (Real.cos t) x) ∧
    (∀ i,RationalJetOn (registeredAngleDenPoly U) Ω ∞ (fun y s=>W.parameter y s i)) := by
  have r (t : ℝ) (i : Ix) : ContDiffAt ℝ 2 (fun p : ℝ×SpaceTimeModel=>W.angle p.1 p.2 i) (t,x) :=
    actual_registered_primitive_joint_reg W.zero W.half (t,x) 2 i
      (((W.zeroSmooth i x hx).contDiffAt (hΩ.mem_nhds hx)).of_le (by simp))
      (((W.halfSmooth i x hx).contDiffAt (hΩ.mem_nhds hx)).of_le (by simp))
  have N (t : ℝ) : W.angle t x 0=1-registeredAngleD U t x := by
    have eq := W.normal x hx (Real.cos t)
    rw [actual_registered_den_poly_eval] at eq
    exact eq
  refine ⟨N,?_,
    fun t i=>((r t i).comp x (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by decide),
    fun t i=>((r t i).comp t (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by decide),
    fun t=>W.curl x hx (Real.cos t),fun i=>?_⟩
  · simp only [CanonicalRotationPrimitive.angle,CanonicalRotationPrimitive.parameter,registeredParamAnglePrimitive,
      Real.cos_zero,actual_registered_primitive_zero]
  · exact actual_registered_primitive_rational U W.zero W.half Ω ∞ i
      (fun y hy=>(W.zeroSmooth i y hy).contDiffAt (hΩ.mem_nhds hy))
      (fun y hy=>(W.halfSmooth i y hy).contDiffAt (hΩ.mem_nhds hy))

theorem actual_originalU_smooth_on
    (Ω : Set SpaceTimeModel) (E : SpaceTimeModel→ℂ) (hE : ContDiffOn ℝ ∞ E Ω) :
    ContDiffOn ℝ ∞ (originalU E) Ω := by
  unfold originalU
  simp only [div_eq_mul_inv]
  exact (contDiffOn_const.sub hE).mul contDiffOn_const

theorem actual_canonical_Maxwell_read_at
    (Ω : Set SpaceTimeModel) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (P : ActualOriginalRotationChart Ω g E Φ F H) (W : CanonicalRotationPrimitive Ω (originalU E) H)
    (t : ℝ) (x : SpaceTimeModel) (hx : x∈Ω) (hχ : chiAngle (originalU E x) t≠0) :
    let U := originalU E
    let χ := fun y=>chiAngle (U y) t
    let V₂ := manuscriptV₂ E (sinAngle t)
    let g' := registeredAngleMetric g U W.angle t
    let P₁ := registeredAngleFirst U Φ F H W.angle t
    let P₂ := registeredAngleSecond U H W.angle t
    ((∀ i j,DifferentiableAt ℝ (fun y=>P₁ y i j) x) ∧
      dTwo (dChartTwo P₁ x)=0 ∧ IsWrittenSelfDual g' P₁ x ∧
      iTwo (realToComplexSlot stationTime) (P₁ x)=chartPotentialOne (fun y=>Φ y/χ y) x) ∧
    ((∀ i j,DifferentiableAt ℝ (fun y=>P₂ y i j) x) ∧
      dTwo (dChartTwo P₂ x)=0 ∧ IsWrittenSelfDual g' P₂ x ∧
      iTwo (realToComplexSlot stationTime) (P₂ x)=chartPotentialOne (fun y=>V₂ y/χ y) x) := by
  let O := P.ernst.isOpen
  obtain ⟨J,hJ,hMet⟩ := P.ernst.frame x hx
  have read := fun y hy=>actual_canonical_primitive_reads Ω (originalU E) H O W y hy
  exact actual_registered_pair_Maxwell_from_original Ω O g E Φ F H W.angle t x hx hχ J hJ hMet
    (fun y hy=>((P.ernst.ernstSmooth y hy).contDiffAt (O.mem_nhds hy)).of_le (by simp))
    (fun y hy=>((P.phiSmooth y hy).contDiffAt (O.mem_nhds hy)).of_le (by simp))
    (fun y hy i=>(read y hy).2.2.1 t i) (fun y hy=>(read y hy).1 t)
    (fun y hy=>(read y hy).2.2.2.2.1 t) P.gNeg
    (fun i j=>((P.FSmooth i j x hx).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp))
    (fun i j=>((P.ernst.Hsmooth i j x hx).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp))
    P.Fskew P.ernst.Hskew P.Fdual P.ernst.Hdual (P.Fclosed x hx) (P.ernst.Hclosed x hx)
    P.Fcontract P.ernst.Hcontract

#print axioms actual_create_canonical_primitive
#print axioms actual_canonical_primitive_reads
#print axioms actual_canonical_Maxwell_read_at
end
end EMClassification.Tod3.StationaryTransform

