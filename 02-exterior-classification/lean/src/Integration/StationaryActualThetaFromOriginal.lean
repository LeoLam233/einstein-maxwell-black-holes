import integration_tod3.StationaryActualQuadraticPrimitive
import integration_tod3.StationaryActualWrittenSelfDual
import integration_tod3.StationaryManuscriptOperands

/-! True closedness and contraction of the manuscript's real
Θ_s, even at χ_s=0, from the same original complex H and Ernst
potential. This is the input to the two actual Poincaré solves. -/
namespace EMClassification.Tod3.StationaryTransform
open StationaryRicci Tod4
open scoped ContDiff BigOperators
noncomputable section

def realThetaProduction (E : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two) (s : ℝ) : Cov2 :=
  readRealTwo (registeredPrimitiveTheta (originalU E) H s)

theorem actual_realComplexExterior_read (P : SpaceTimeModel→Two) (x : SpaceTimeModel)
    (hP : ∀ i j,DifferentiableAt ℝ (fun y=>P y i j) x) (i j k : Ix) :
    exteriorDerivative (readRealTwo P) x i j k=(dTwo (dChartTwo P x) i j k).re := by
  have h (i j k : Ix) :
      chartPartial (fun y=>readRealTwo P y j k) x i=(dChartTwo P x i j k).re := by
    unfold chartPartial dChartTwo dSlot
    exact congrArg (fun B : SpaceTimeModel→L[ℝ] ℝ=>B (eAxis i))
      (Complex.reCLM.hasFDerivAt.comp x (hP j k).hasFDerivAt).fderiv
  unfold exteriorDerivative dTwo
  simp only [h,Complex.add_re]

theorem actual_fixed_chart_theta_from_Ernst
    (g : Cov2) (E : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two) (s : ℝ)
    (x : SpaceTimeModel) (J : R4) (hJ : IsUnit J.det)
    (hMet : g x=J.transpose*ηLorentzFour*J)
    (hE : DifferentiableAt ℝ E x)
    (hH : ∀ i j,DifferentiableAt ℝ (fun y=>H y i j) x)
    (alt : skew (H x)) (dual : IsWrittenSelfDual g H x)
    (closed : dTwo (dChartTwo H x)=0)
    (hTH : iTwo (realToComplexSlot stationTime) (H x)=chartPotentialOne E x) :
    let G := realThetaProduction E H s
    let χ := registeredPrimitiveChi (originalU E) s
    let D := fun y=>Complex.normSq (χ y)
    (∀ i j,G x i j= -G x j i) ∧
      (∀ i j k,exteriorDerivative G x i j k=0) ∧
      (∀ j,G x 0 j=chartPartial D x j) ∧
      (∀ i j,DifferentiableAt ℝ (fun y=>registeredPrimitiveTheta (originalU E) H s y i j) x) := by
  let χ := registeredPrimitiveChi (originalU E) s
  let C := manuscriptC H (s:ℂ)
  let χb := fun y=>star (χ y)
  let Cb := fun y=>conjugateTwo (C y)
  let Θ := thetaForm χ χb C Cb
  have eqχ : χ=manuscriptChi E (s:ℂ) := rfl
  have eqΘ : Θ=registeredPrimitiveTheta (originalU E) H s := rfl
  have hχ : DifferentiableAt ℝ χ x := by
    have e : χ=(fun y=>(1+(s:ℂ))/2+((s:ℂ)-1)/2*E y) := by
      funext y
      unfold χ registeredPrimitiveChi denominator originalU
      ring
    rw [e]
    exact (differentiableAt_const _).add ((differentiableAt_const _).mul hE)
  have hχb : DifferentiableAt ℝ χb x :=
    Complex.conjLIE.toContinuousLinearMap.differentiableAt.comp x hχ
  have hC (i j : Ix) : DifferentiableAt ℝ (fun y=>C y i j) x := by
    change DifferentiableAt ℝ (fun y=>(((s:ℂ)-1)/2)*H y i j) x
    exact (differentiableAt_const _).mul (hH i j)
  have hCb (i j : Ix) : DifferentiableAt ℝ (fun y=>Cb y i j) x :=
    Complex.conjLIE.toContinuousLinearMap.differentiableAt.comp x (hC i j)
  have skC : skew (C x) := by
    intro i j
    change (((s:ℂ)-1)/2)*H x i j= -((((s:ℂ)-1)/2)*H x j i)
    rw [alt i j,mul_neg]
  have skCb : skew (Cb x) := by
    intro i j
    change star (C x i j)= -star (C x j i)
    rw [skC i j,star_neg]
  have hCT : iTwo (realToComplexSlot stationTime) (C x)=chartPotentialOne χ x :=
    (actual_manuscript_initial_contractions E H _ (s:ℂ) 0 x hE hTH).1
  have hCbT : iTwo (realToComplexSlot stationTime) (Cb x)=chartPotentialOne χb x := by
    funext i
    rw [actual_iTwo_conjugate_real stationTime (C x) i]
    change star (iTwo (realToComplexSlot stationTime) (C x) i)=dSlot χb x i
    rw [hCT,actual_dSlot_star χ x i hχ]
    rfl
  have hCClosed : dTwo (dChartTwo C x)=0 := actual_const_scale_complex_closed H _ x hH closed
  have hOpp := actual_written_opposite_wedge g C C x J hJ hMet skC skC
    (actual_writtenSelfDual_complex_scale g H (fun _=>((s:ℂ)-1)/2) x dual).1
    (actual_writtenSelfDual_complex_scale g H (fun _=>((s:ℂ)-1)/2) x dual).1
  have hΘClosed := actual_theta_closed χ χb C Cb (realToComplexSlot stationTime) x
    hχ hχb hC hCb skC skCb hCClosed (actual_conjugate_two_closed C x hC hCClosed) hCT hCbT hOpp
  have hΘD (i j : Ix) : DifferentiableAt ℝ (fun y=>Θ y i j) x :=
    (hχb.mul (hC i j)).add (hχ.mul (hCb i j))
  have hΘT := actual_theta_contraction χ χb C Cb (realToComplexSlot stationTime) x hχ hχb hCT hCbT
  change (∀ i j,readRealTwo Θ x i j= -readRealTwo Θ x j i) ∧
    (∀ i j k,exteriorDerivative (readRealTwo Θ) x i j k=0) ∧
    (∀ j,readRealTwo Θ x 0 j=chartPartial (fun y=>Complex.normSq (χ y)) x j) ∧ _
  refine ⟨?_,?_,?_,fun i j=>hΘD i j⟩
  · intro i j
    unfold readRealTwo Θ thetaForm
    simp only [skC i j,skCb i j,mul_neg, ← neg_add_rev,Complex.neg_re,add_comm]
  · intro i j k
    rw [actual_realComplexExterior_read Θ x hΘD i j k,hΘClosed]
    rfl
  · intro j
    have p : (fun y=>χ y*χb y)=(fun y=>(Complex.normSq (χ y):ℂ)) := by
      funext y
      rw [actual_normSq_real_denominator]
      exact mul_comm _ _
    have hR : DifferentiableAt ℝ (fun y=>Complex.normSq (χ y)) x := by
      have re : DifferentiableAt ℝ (fun y=>(χ y).re) x := Complex.reCLM.differentiableAt.comp x hχ
      have im : DifferentiableAt ℝ (fun y=>(χ y).im) x := Complex.imCLM.differentiableAt.comp x hχ
      simp only [Complex.normSq_apply]
      exact (re.mul re).add (im.mul im)
    rw [p] at hΘT
    have h := congrArg (fun a : One=>a j) hΘT
    have l : iTwo (realToComplexSlot stationTime) (Θ x) j=Θ x 0 j := by
      simp [iTwo,realToComplexSlot,stationTime,Fin.sum_univ_succ]
    change iTwo (realToComplexSlot stationTime) (Θ x) j=dSlot (fun y=>(Complex.normSq (χ y):ℂ)) x j at h
    rw [l,actual_realEmb_chartPartial _ x j hR] at h
    exact congrArg Complex.re h

theorem actual_registered_theta_smooth
    (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two) (s : ℝ) (x : SpaceTimeModel) (n : ℕ∞ω)
    (hU : ContDiffAt ℝ n U x) (hH : ∀ i j,ContDiffAt ℝ n (fun y=>H y i j) x) (i j : Ix) :
    ContDiffAt ℝ n (fun y=>registeredPrimitiveTheta U H s y i j) x ∧
      ContDiffAt ℝ n (fun y=>Complex.normSq (registeredPrimitiveChi U s y)) x := by
  let χ := registeredPrimitiveChi U s
  have hχ : ContDiffAt ℝ n χ x := hU.add (contDiffAt_const.mul (contDiffAt_const.sub hU))
  have hχb : ContDiffAt ℝ n (fun y=>star (χ y)) x :=
    Complex.conjLIE.toContinuousLinearMap.contDiff.contDiffAt.comp x hχ
  have hC : ContDiffAt ℝ n (fun y=>((s:ℂ)-1)/2*H y i j) x := contDiffAt_const.mul (hH i j)
  have hCb : ContDiffAt ℝ n (fun y=>star (((s:ℂ)-1)/2*H y i j)) x :=
    Complex.conjLIE.toContinuousLinearMap.contDiff.contDiffAt.comp x hC
  have r : ContDiffAt ℝ n (fun y=>(χ y).re) x := Complex.reCLM.contDiff.contDiffAt.comp x hχ
  have j : ContDiffAt ℝ n (fun y=>(χ y).im) x := Complex.imCLM.contDiff.contDiffAt.comp x hχ
  exact ⟨(hχb.mul hC).add (hχ.mul hCb),by simp only [Complex.normSq_apply]; exact (r.mul r).add (j.mul j)⟩

#print axioms actual_realComplexExterior_read
#print axioms actual_fixed_chart_theta_from_Ernst
#print axioms actual_registered_theta_smooth
end
end EMClassification.Tod3.StationaryTransform

