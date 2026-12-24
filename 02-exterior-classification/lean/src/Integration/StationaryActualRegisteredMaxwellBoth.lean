import integration_tod3.StationaryActualAuxiliaryMaxwellRead
import integration_tod3.StationaryActualQuadraticPrimitive
import integration_tod3.StationaryManuscriptOperands

/-! Both production C30R rotated complex Maxwell fields at one
regular angle, from the same original chart potentials and
real primitive. The domain is restricted to the actual open
regular denominator locus, not a separate Maxwell solution. -/
namespace EMClassification.Tod3.StationaryTransform
open Set Filter StationaryRicci Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_chi_angle_contDiffAt (U : SpaceTimeModel→ℂ) (t : ℝ) (x : SpaceTimeModel)
    (n : ℕ∞ω) (hU : ContDiffAt ℝ n U x) :
    ContDiffAt ℝ n (fun y=>chiAngle (U y) t) x :=
  hU.add (contDiffAt_const.mul (contDiffAt_const.sub hU))

theorem actual_angle_auxiliary_matches (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (t : ℝ) :
    let U := originalU E
    let χ := fun y=>chiAngle (U y) t
    let D := registeredAngleD U t
    let C := manuscriptC H (cosAngle t)
    let a := sinAngle t
    registeredAngleFirst U Φ F H w t=actualAuxiliaryP χ Φ (fun _=>stationTime) (w t) D F C ∧
    registeredAngleSecond U H w t=actualAuxiliaryP χ (manuscriptV₂ E a) (fun _=>stationTime) (w t) D (manuscriptL₂ H a) C := by
  dsimp only
  constructor
  · unfold registeredAngleFirst actualAuxiliaryP
    have e : (fun y=>writtenAngleZFirst (originalU E y) (Φ y) (F y) (H y) t)=
        actualAuxiliaryZ F (manuscriptC H (cosAngle t)) (fun y=>chiAngle (originalU E y) t) Φ := by
      funext x i j
      unfold writtenAngleZFirst actualAuxiliaryZ subtractComplexField manuscriptC scaleForm gAngle rotatedG chiAngle
      simp only [div_eq_mul_inv,mul_inv]
      ring
    rw [e]
  · unfold registeredAngleSecond actualAuxiliaryP
    have e : (fun y=>writtenAngleZSecond (originalU E y) (H y) t)=
        actualAuxiliaryZ (manuscriptL₂ H (sinAngle t)) (manuscriptC H (cosAngle t))
          (fun y=>chiAngle (originalU E y) t) (manuscriptV₂ E (sinAngle t)) := by
      funext x i j
      unfold writtenAngleZSecond secondZ actualAuxiliaryZ subtractComplexField manuscriptL₂ manuscriptC manuscriptV₂ originalW scaleForm rotatedG chiAngle
      simp only [div_eq_mul_inv,mul_inv]
      ring
    rw [e]

theorem actual_registered_pair_Maxwell_from_original
    (Ω : Set SpaceTimeModel) (hΩ : IsOpen Ω) (g : Cov2) (E Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (w : ℝ→SpaceTimeModel→V4) (t : ℝ) (x : SpaceTimeModel) (hx : x∈Ω)
    (hχ : chiAngle (originalU E x) t≠0) (J : R4) (hJ : IsUnit J.det)
    (hMet : g x=J.transpose*ηLorentzFour*J)
    (hE : ∀ y∈Ω,ContDiffAt ℝ 2 E y) (hΦ : ∀ y∈Ω,ContDiffAt ℝ 2 Φ y)
    (wreg : ∀ y∈Ω,∀ i,DifferentiableAt ℝ (fun z=>w t z i) y)
    (wT : ∀ y∈Ω,w t y 0=1-registeredAngleD (originalU E) t y)
    (wd : ∀ y∈Ω,dOne (dChartOne (fun z=>realToComplexSlot (w t z)) y)=
      registeredPrimitiveTheta (originalU E) H (Real.cos t) y)
    (hLor : ∀ y∈Ω,(g y).det<0)
    (regF : ∀ i j,DifferentiableAt ℝ (fun z=>F z i j) x)
    (regH : ∀ i j,DifferentiableAt ℝ (fun z=>H z i j) x)
    (Fs : ∀ y∈Ω,skew (F y)) (Hs : ∀ y∈Ω,skew (H y))
    (Fdual : ∀ y∈Ω,IsWrittenSelfDual g F y) (Hdual : ∀ y∈Ω,IsWrittenSelfDual g H y)
    (Fc : dTwo (dChartTwo F x)=0) (Hc : dTwo (dChartTwo H x)=0)
    (FT : ∀ y∈Ω,iTwo (realToComplexSlot stationTime) (F y)=chartPotentialOne Φ y)
    (HT : ∀ y∈Ω,iTwo (realToComplexSlot stationTime) (H y)=chartPotentialOne E y) :
    let U := originalU E
    let χ := fun y=>chiAngle (U y) t
    let V₂ := manuscriptV₂ E (sinAngle t)
    let g' := registeredAngleMetric g U w t
    let P₁ := registeredAngleFirst U Φ F H w t
    let P₂ := registeredAngleSecond U H w t
    ((∀ i j,DifferentiableAt ℝ (fun y=>P₁ y i j) x) ∧
      dTwo (dChartTwo P₁ x)=0 ∧ IsWrittenSelfDual g' P₁ x ∧
      iTwo (realToComplexSlot stationTime) (P₁ x)=chartPotentialOne (fun y=>Φ y/χ y) x) ∧
    ((∀ i j,DifferentiableAt ℝ (fun y=>P₂ y i j) x) ∧
      dTwo (dChartTwo P₂ x)=0 ∧ IsWrittenSelfDual g' P₂ x ∧
      iTwo (realToComplexSlot stationTime) (P₂ x)=chartPotentialOne (fun y=>V₂ y/χ y) x) := by
  let U := originalU E
  let χ := fun y=>chiAngle (U y) t
  let D := registeredAngleD U t
  let C := manuscriptC H (cosAngle t)
  let L := manuscriptL₂ H (sinAngle t)
  let V := manuscriptV₂ E (sinAngle t)
  let X := Ω∩{y | χ y≠0}
  have hU (y : SpaceTimeModel) (hy : y∈Ω) : ContDiffAt ℝ 2 U y := by
    change ContDiffAt ℝ 2 (fun z=>(1-E z)/2) y
    simp only [div_eq_mul_inv]
    exact (contDiffAt_const.sub (hE y hy)).mul contDiffAt_const
  have regχ (y : SpaceTimeModel) (hy : y∈Ω) : ContDiffAt ℝ 2 χ y :=
    actual_chi_angle_contDiffAt U t y 2 (hU y hy)
  have hX : IsOpen X := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    exact inter_mem (hΩ.mem_nhds hy.1)
      ((regχ y hy.1).continuousAt.eventually (isOpen_compl_singleton.mem_nhds hy.2))
  have hxX : x∈X := ⟨hx,hχ⟩
  have regW (y : SpaceTimeModel) (hy : y∈X) (i : Ix) :
      DifferentiableAt ℝ (fun z=>realToComplexSlot (w t z) i) y :=
    Complex.ofRealCLM.differentiableAt.comp y (wreg y hy.1 i)
  have Dreg (y : SpaceTimeModel) (hy : y∈X) : 0<D y ∧ (D y:ℂ)=star (χ y)*χ y :=
    ⟨Complex.normSq_pos.mpr hy.2,actual_normSq_real_denominator (χ y)⟩
  have wt (y : SpaceTimeModel) (hy : y∈X) : (∑ i,stationTime i*w t y i)=1-D y := by
    simpa [stationTime,ite_mul] using wT y hy.1
  have ctrl (y : SpaceTimeModel) (hy : y∈Ω) :
      iTwo (realToComplexSlot stationTime) (C y)=chartPotentialOne χ y ∧
      iTwo (realToComplexSlot stationTime) (L y)=chartPotentialOne V y :=
    actual_manuscript_initial_contractions E H _ (cosAngle t) (sinAngle t) y
      ((hE y hy).differentiableAt (by simp)) (HT y hy)
  have Cclosed : dTwo (dChartTwo C x)=0 := actual_const_scale_complex_closed H _ x regH Hc
  have Lclosed : dTwo (dChartTwo L x)=0 := actual_const_scale_complex_closed H _ x regH Hc
  have Creg (i j : Ix) : DifferentiableAt ℝ (fun z=>C z i j) x :=
    (differentiableAt_const _).mul (regH i j)
  have Lreg (i j : Ix) : DifferentiableAt ℝ (fun z=>L z i j) x :=
    (differentiableAt_const _).mul (regH i j)
  have Vreg (y : SpaceTimeModel) (hy : y∈X) : ContDiffAt ℝ 2 V y :=
    contDiffAt_const.mul (contDiffAt_const.sub (hU y hy.1))
  have Cdual (y : SpaceTimeModel) (hy : y∈X) : IsWrittenSelfDual g C y :=
    actual_writtenSelfDual_complex_scale g H _ y (Hdual y hy.1)
  have Ldual (y : SpaceTimeModel) (hy : y∈X) : IsWrittenSelfDual g L y :=
    actual_writtenSelfDual_complex_scale g H _ y (Hdual y hy.1)
  have Csk (y : SpaceTimeModel) (hy : y∈X) : skew (C y) := by
    intro i j
    change ((cosAngle t-1)/2)*H y i j= -(((cosAngle t-1)/2)*H y j i)
    rw [Hs y hy.1 i j,mul_neg]
  have Lsk (y : SpaceTimeModel) (hy : y∈X) : skew (L y) := by
    intro i j
    change (-sinAngle t/2)*H y i j= -((-sinAngle t/2)*H y j i)
    rw [Hs y hy.1 i j,mul_neg]
  have curlX : dOne (dChartOne (fun z=>realToComplexSlot (w t z)) x)=
      thetaForm χ (fun y=>star (χ y)) C (fun y=>conjugateTwo (C y)) x := wd x hx
  have p₁ := actual_writtenAuxiliary_Maxwell_from_original X hX x hxX χ Φ (fun _=>stationTime) (w t)
    D g F C J hJ hMet (fun y hy=>regχ y hy.1) (fun y hy=>hΦ y hy.1) regW regF Creg
    Dreg wt (fun y hy=>hLor y hy.1) (fun y hy=>Fs y hy.1) Csk (fun y hy=>Fdual y hy.1) Cdual Fc Cclosed
    curlX (fun y hy=>(ctrl y hy.1).1) (fun y hy=>FT y hy.1)
  have p₂ := actual_writtenAuxiliary_Maxwell_from_original X hX x hxX χ V (fun _=>stationTime) (w t)
    D g L C J hJ hMet (fun y hy=>regχ y hy.1) Vreg regW Lreg Creg
    Dreg wt (fun y hy=>hLor y hy.1) Lsk Csk Ldual Cdual Lclosed Cclosed
    curlX (fun y hy=>(ctrl y hy.1).1) (fun y hy=>(ctrl y hy.1).2)
  obtain ⟨e₁,e₂⟩ := actual_angle_auxiliary_matches E Φ F H w t
  dsimp only
  rw [e₁,e₂]
  exact ⟨p₁,p₂⟩

#print axioms actual_angle_auxiliary_matches
#print axioms actual_registered_pair_Maxwell_from_original
end
end EMClassification.Tod3.StationaryTransform

