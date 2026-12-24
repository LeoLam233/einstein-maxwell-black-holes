import integration_tod3.StationaryActualWrittenSelfDual

/-! A source-faithful consumer for one of the two auxiliary
Maxwell forms. The new potential is the actual local quotient,
the wedge vanishes by the true oriented normal frame, and the
closed complex form is the only field used in the conclusion. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualAuxiliaryZ (L C : SpaceTimeModel→Two) (χ V : SpaceTimeModel→ℂ)
    (x : SpaceTimeModel) : Two := subtractComplexField (L x) (C x) (V x/χ x)

def actualAuxiliaryP (χ V : SpaceTimeModel→ℂ) (T w : SpaceTimeModel→V4) (D : SpaceTimeModel→ℝ)
    (L C : SpaceTimeModel→Two) : SpaceTimeModel→Two :=
  rankScaledField (fun y=>star (χ y)) T w D (actualAuxiliaryZ L C χ V)

theorem actual_real_smooth_complex_inverse
    (χ : SpaceTimeModel→ℂ) (x : SpaceTimeModel) (n : ℕ∞ω)
    (hχ : ContDiffAt ℝ n χ x) (h0 : χ x≠0) :
    ContDiffAt ℝ n (fun y=>(χ y)⁻¹) x := by
  have hre : ContDiffAt ℝ n (fun y=>(χ y).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x hχ
  have him : ContDiffAt ℝ n (fun y=>(χ y).im) x :=
    Complex.imCLM.contDiff.contDiffAt.comp x hχ
  have hN : ContDiffAt ℝ n (fun y=>Complex.normSq (χ y)) x := by
    simp only [Complex.normSq_apply]
    exact (hre.mul hre).add (him.mul him)
  have hinvN : ContDiffAt ℝ n (fun y=>(Complex.normSq (χ y))⁻¹) x :=
    hN.inv (Complex.normSq_pos.mpr h0).ne'
  have hreal : ContDiffAt ℝ n (fun y=>((Complex.normSq (χ y))⁻¹ : ℝ)) x := hinvN
  have hco : ContDiffAt ℝ n (fun y=>(((Complex.normSq (χ y))⁻¹ : ℝ):ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hreal
  have hbar : ContDiffAt ℝ n (fun y=>star (χ y)) x :=
    Complex.conjLIE.toContinuousLinearMap.contDiff.contDiffAt.comp x hχ
  have eq : (fun y=>(χ y)⁻¹)=ᶠ[𝓝 x] (fun y=>star (χ y)*(((Complex.normSq (χ y))⁻¹ : ℝ):ℂ)) := by
    filter_upwards [hχ.continuousAt.eventually (isOpen_compl_singleton.mem_nhds h0)] with y hy
    rw [Complex.ofReal_inv]
    have hb : star (χ y)≠0 := star_ne_zero.mpr hy
    have hd : (Complex.normSq (χ y):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hy).ne'
    field_simp [hy,hd,hb]
    rw [actual_normSq_real_denominator,mul_div_assoc,div_self hy,mul_one]
  exact (hbar.mul hco).congr_of_eventuallyEq eq


theorem actual_writtenAuxiliary_Maxwell_from_original
    (U : Set SpaceTimeModel) (hU : IsOpen U) (x : SpaceTimeModel) (hx : x∈U)
    (χ V : SpaceTimeModel→ℂ) (T w : SpaceTimeModel→V4) (D : SpaceTimeModel→ℝ)
    (g : Cov2) (L C : SpaceTimeModel→Two) (J : R4)
    (hJ : IsUnit J.det) (hMet : g x=J.transpose*ηLorentzFour*J)
    (regχ : ∀ y∈U,ContDiffAt ℝ 2 χ y) (regV : ∀ y∈U,ContDiffAt ℝ 2 V y)
    (regW : ∀ y∈U,∀ i,DifferentiableAt ℝ (fun z=>realToComplexSlot (w z) i) y)
    (regL : ∀ i j,DifferentiableAt ℝ (fun z=>L z i j) x)
    (regC : ∀ i j,DifferentiableAt ℝ (fun z=>C z i j) x)
    (Dreg : ∀ y∈U,0<D y ∧ (D y:ℂ)=star (χ y)*χ y)
    (wT : ∀ y∈U,(∑ i,T y i*w y i)=1-D y)
    (hLor : ∀ y∈U,(g y).det<0)
    (Ls : ∀ y∈U,skew (L y)) (Cs : ∀ y∈U,skew (C y))
    (Ldual : ∀ y∈U,IsWrittenSelfDual g L y)
    (Cdual : ∀ y∈U,IsWrittenSelfDual g C y)
    (Lc : dTwo (dChartTwo L x)=0) (Cc : dTwo (dChartTwo C x)=0)
    (wΘ : dOne (dChartOne (fun y=>realToComplexSlot (w y)) x)=
      thetaForm χ (fun y=>star (χ y)) C (fun y=>conjugateTwo (C y)) x)
    (cT : ∀ y∈U,iTwo (realToComplexSlot (T y)) (C y)=chartPotentialOne χ y)
    (lT : ∀ y∈U,iTwo (realToComplexSlot (T y)) (L y)=chartPotentialOne V y) :
    let P := actualAuxiliaryP χ V T w D L C
    let g' := transformedPhysicalMetric T w D g
    (∀ i j,DifferentiableAt ℝ (fun y=>P y i j) x) ∧
      dTwo (dChartTwo P x)=0 ∧ IsWrittenSelfDual g' P x ∧
      iTwo (realToComplexSlot (T x)) (P x)=chartPotentialOne (fun y=>V y/χ y) x := by
  let Φ := fun y=>V y/χ y
  let Z := actualAuxiliaryZ L C χ V
  let g' := transformedPhysicalMetric T w D g
  let P := actualAuxiliaryP χ V T w D L C
  let Cbar : SpaceTimeModel→Two := fun y=>conjugateTwo (C y)
  let χbar := fun y=>star (χ y)
  let P₀ : SpaceTimeModel→Two := fun y=>newField (χbar y) (Z y) (realToComplexSlot (w y)) (chartPotentialOne Φ y)
  have chiNZ (y : SpaceTimeModel) (hy : y∈U) : χ y≠0 := by
    intro hc
    have eq := (Dreg y hy).2
    rw [hc,mul_zero] at eq
    exact (Complex.ofReal_ne_zero.mpr (Dreg y hy).1.ne') eq
  have hΦ (y : SpaceTimeModel) (hy : y∈U) : ContDiffAt ℝ 2 Φ y := by
    unfold Φ
    simp only [div_eq_mul_inv]
    exact (regV y hy).mul (actual_real_smooth_complex_inverse χ y 2 (regχ y hy) (chiNZ y hy))
  have eqV (y : SpaceTimeModel) (hy : y∈U) : V=ᶠ[𝓝 y] (fun z=>χ z*Φ z) := by
    have E : ∀ᶠ z in 𝓝 y,z∈U := hU.mem_nhds hy
    filter_upwards [E] with z hz
    unfold Φ
    rw [mul_comm (χ z) (V z/χ z),div_mul_cancel₀ _ (chiNZ z hz)]
  have regb : DifferentiableAt ℝ χbar x :=
    Complex.conjLIE.toContinuousLinearMap.differentiableAt.comp x ((regχ x hx).differentiableAt (by decide))
  have Zs (y : SpaceTimeModel) (hy : y∈U) : skew (Z y) := by
    intro i j
    unfold Z actualAuxiliaryZ subtractComplexField
    rw [Ls y hy i j,Cs y hy i j]
    ring
  have bsk : skew (Cbar x) := by
    intro i j
    unfold Cbar conjugateTwo
    rw [Cs x hx i j,star_neg]
  have bT : iTwo (realToComplexSlot (T x)) (Cbar x)=chartPotentialOne χbar x := by
    funext a
    rw [actual_iTwo_conjugate_real _ _ a,cT x hx]
    unfold chartPotentialOne χbar
    rw [actual_dSlot_star χ x a ((regχ x hx).differentiableAt (by decide))]
  have Zd (y : SpaceTimeModel) (hy : y∈U) : IsWrittenSelfDual g Z y :=
    actual_writtenSelfDual_subtract_field g L C Φ y (Ldual y hy) (Cdual y hy)
  have orth : wedge22 (Cbar x) (Z x)=0 :=
    actual_written_opposite_wedge g C Z x J hJ hMet (Cs x hx) (Zs x hx) (Cdual x hx).1 (Zd x hx).1
  have hV (y : SpaceTimeModel) (hy : y∈U) (i : Ix) :
      iTwo (realToComplexSlot (T y)) (Z y) i=χ y*chartPotentialOne Φ y i :=
    actual_contraction_Z_for_chart_quotient χ V Φ C L (realToComplexSlot (T y)) y
      ((regχ y hy).differentiableAt (by decide)) ((hΦ y hy).differentiableAt (by decide))
      (eqV y hy) (cT y hy) (lT y hy) i
  have P_eq : P=ᶠ[𝓝 x] P₀ := by
    have E : ∀ᶠ y in 𝓝 x,y∈U := hU.mem_nhds hx
    filter_upwards [E] with y hy
    exact actual_rankScaled_displayed_complex χ χbar T w D Z (chartPotentialOne Φ) y
        (Dreg y hy).1 (Dreg y hy).2 (Zs y hy) (hV y hy)
  have hdP₀ (i j : Ix4) : DifferentiableAt ℝ (fun y=>P₀ y i j) x := by
    have z : DifferentiableAt ℝ (fun y=>Z y i j) x :=
      (regL i j).sub (((hΦ x hx).differentiableAt (by decide)).mul (regC i j))
    have hθ := chartPotentialOne_differentiable Φ x (hΦ x hx)
    exact (regb.mul z).add (((regW x hx i).mul (hθ j)).sub ((regW x hx j).mul (hθ i)))
  have hdP (i j : Ix) : DifferentiableAt ℝ (fun y=>P y i j) x := (hdP₀ i j).congr_of_eventuallyEq
    (P_eq.mono (fun _ h=>congrArg (fun Q : Two=>Q i j) h))
  have hcP₀ : dTwo (dChartTwo P₀ x)=0 :=
    actual_auxiliary_from_original_contractions χ χbar V Φ
      (fun y=>realToComplexSlot (w y)) (fun y=>realToComplexSlot (T y)) L C Cbar x
      regL regC ((regχ x hx).differentiableAt (by decide)) regb (hΦ x hx) (eqV x hx) (regW x hx)
      (Ls x hx) (Cs x hx) bsk Lc Cc wΘ (cT x hx) bT (lT x hx) orth
  have hdual : IsWrittenSelfDual g' P x := by
    obtain ⟨hd₁,hd₂⟩ := actual_rank_Hodge_dual_pair T w D g Z x (Dreg x hx).1 (wT x hx)
      (hLor x hx) (Zd x hx).1 (Zd x hx).2
    exact actual_writtenSelfDual_complex_scale g' (rankUnscaledField T w D Z) χbar x ⟨hd₁,hd₂⟩
  have hpot : iTwo (realToComplexSlot (T x)) (P x)=chartPotentialOne Φ x := by
    rw [P_eq.self_of_nhds]
    exact actual_auxiliary_normalized_potential χ χbar V Φ
      (fun y=>realToComplexSlot (w y)) (fun y=>realToComplexSlot (T y)) L C x (D x:ℂ)
      (chiNZ x hx) ((regχ x hx).differentiableAt (by decide)) ((hΦ x hx).differentiableAt (by decide))
      (eqV x hx) (Ls x hx) (Cs x hx) (cT x hx) (lT x hx) (Dreg x hx).2
      (by
        have e := congrArg (fun r : ℝ=>(r:ℂ)) (wT x hx)
        simpa only [realToComplexSlot,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sub,
          Complex.ofReal_one] using e)
  exact ⟨hdP,(actual_dChartTwo_congr P_eq).symm ▸ hcP₀,hdual,hpot⟩

#print axioms actual_writtenAuxiliary_Maxwell_from_original
end
end EMClassification.Tod3.StationaryTransform

