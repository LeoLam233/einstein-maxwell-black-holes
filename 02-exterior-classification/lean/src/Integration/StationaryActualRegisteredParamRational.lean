import integration_tod3.StationaryRationalComplex
import integration_tod3.StationaryRationalRankMetric
import integration_tod3.StationaryRationalResidual
import integration_tod3.StationaryActualAngleInitialValue

/-! Concrete C30R polynomial denominator D=|U+s(1-U)|²,
the actual rank metric and the two stationary Maxwell slots.
The second form is carried without its explicit factor a; its
quadratic source is multiplied by 1-s². -/
namespace EMClassification.Tod3.StationaryTransform
open StationaryRicci
open scoped Polynomial BigOperators ContDiff
noncomputable section

def registeredChiRePoly (U : SpaceTimeModel→ℂ) : JetPoly SpaceTimeModel :=
  .add (.chart (fun x=>(U x).re)) (.mul .parameter (.chart (fun x=>1-(U x).re)))

def registeredChiImPoly (U : SpaceTimeModel→ℂ) : JetPoly SpaceTimeModel :=
  .add (.chart (fun x=>(U x).im)) (.mul .parameter (.chart (fun x=> -(U x).im)))

def registeredAngleDenPoly (U : SpaceTimeModel→ℂ) : JetPoly SpaceTimeModel :=
  .add (.mul (registeredChiRePoly U) (registeredChiRePoly U))
    (.mul (registeredChiImPoly U) (registeredChiImPoly U))

def registeredChiParameter (U : SpaceTimeModel→ℂ) (x : SpaceTimeModel) (s : ℝ) : ℂ :=
  denominator (U x) (s:ℂ)

theorem actual_registered_chi_re_eval (U : SpaceTimeModel→ℂ) (x : SpaceTimeModel) (s : ℝ) :
    (registeredChiRePoly U).eval x s=(registeredChiParameter U x s).re := by
  simp only [registeredChiRePoly,registeredChiParameter,denominator,JetPoly.eval,Complex.add_re,
    Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.one_re]

theorem actual_registered_chi_im_eval (U : SpaceTimeModel→ℂ) (x : SpaceTimeModel) (s : ℝ) :
    (registeredChiImPoly U).eval x s=(registeredChiParameter U x s).im := by
  simp only [registeredChiImPoly,registeredChiParameter,denominator,JetPoly.eval,Complex.add_im,
    Complex.mul_im,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.one_im,zero_sub]

theorem actual_registered_den_poly_eval (U : SpaceTimeModel→ℂ) (x : SpaceTimeModel) (s : ℝ) :
    (registeredAngleDenPoly U).eval x s=Complex.normSq (registeredChiParameter U x s) := by
  simp only [registeredAngleDenPoly,JetPoly.eval,actual_registered_chi_re_eval,
    actual_registered_chi_im_eval,Complex.normSq_apply]

theorem actual_registered_den_poly_reg
    (U : SpaceTimeModel→ℂ) (x : SpaceTimeModel) (n : ℕ∞ω)
    (h : ContDiffAt ℝ n U x) :
    (registeredChiRePoly U).reg n x ∧ (registeredChiImPoly U).reg n x ∧ (registeredAngleDenPoly U).reg n x := by
  have hre : ContDiffAt ℝ n (fun y=>(U y).re) x := Complex.reCLM.contDiff.contDiffAt.comp x h
  have him : ContDiffAt ℝ n (fun y=>(U y).im) x := Complex.imCLM.contDiff.contDiffAt.comp x h
  have r : (registeredChiRePoly U).reg n x := ⟨hre,True.intro,contDiffAt_const.sub hre⟩
  have i : (registeredChiImPoly U).reg n x := ⟨him,True.intro,him.neg⟩
  exact ⟨r,i,⟨r,r⟩,⟨i,i⟩⟩

theorem actual_registered_chi_ratJet
    (U : SpaceTimeModel→ℂ) (Ω : Set SpaceTimeModel) (n : ℕ∞ω)
    (hU : ∀ x∈Ω,ContDiffAt ℝ n U x) :
    ComplexRationalJetOn (registeredAngleDenPoly U) Ω n (registeredChiParameter U) := by
  let D := registeredAngleDenPoly U
  exact ⟨actual_ratJetOn_congr D Ω n
      (actual_ratJetOn_poly D (registeredChiRePoly U) Ω n (fun x hx=>(actual_registered_den_poly_reg U x n (hU x hx)).1))
      (fun x _ s _=>actual_registered_chi_re_eval U x s),
    actual_ratJetOn_congr D Ω n
      (actual_ratJetOn_poly D (registeredChiImPoly U) Ω n (fun x hx=>(actual_registered_den_poly_reg U x n (hU x hx)).2.1))
      (fun x _ s _=>actual_registered_chi_im_eval U x s)⟩

def registeredParamMetric (g₀ : Cov2) (U : SpaceTimeModel→ℂ)
    (wp : SpaceTimeModel→ℝ→V4) (s : ℝ) : Cov2 :=
  fun x=>actualRankMetric (g₀ x) stationTime (wp x s) ((registeredAngleDenPoly U).eval x s)

def registeredParamFirstComplex (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (wp : SpaceTimeModel→ℝ→V4) (x : SpaceTimeModel) (s : ℝ) : Two :=
  scaleForm (star (registeredChiParameter U x s))
    (pullActualTwo (fun a i=>(actualRankA stationTime (wp x s) ((registeredAngleDenPoly U).eval x s) a i:ℂ))
      (fun i j=>F x i j-Φ x*rotatedG (U x) (s:ℂ) (H x i j)))

def registeredParamSecondNoAmplitude (U : SpaceTimeModel→ℂ) (H : SpaceTimeModel→Two)
    (wp : SpaceTimeModel→ℝ→V4) (x : SpaceTimeModel) (s : ℝ) : Two :=
  scaleForm (star (registeredChiParameter U x s))
    (pullActualTwo (fun a i=>(actualRankA stationTime (wp x s) ((registeredAngleDenPoly U).eval x s) a i:ℂ))
      (fun i j=> -(H x i j)/(2*registeredChiParameter U x s)))

theorem actual_complexRatJetOn_pullMatrix
    (D : JetPoly SpaceTimeModel) (Ω : Set SpaceTimeModel) (n : ℕ∞ω)
    (A : SpaceTimeModel→ℝ→R4) (P : SpaceTimeModel→ℝ→Two)
    (hA : ∀ a i,RationalJetOn D Ω n (fun x s=>A x s a i))
    (hP : ∀ a b,ComplexRationalJetOn D Ω n (fun x s=>P x s a b)) (i j : Ix) :
    ComplexRationalJetOn D Ω n (fun x s=>pullActualTwo (fun a b=>(A x s a b:ℂ)) (P x s) i j) := by
  unfold pullActualTwo
  apply actual_complexRatJetOn_sum D Ω n Finset.univ
  intro a _
  apply actual_complexRatJetOn_sum D Ω n Finset.univ
  intro b _
  exact actual_complexRatJetOn_mul D Ω n
    (actual_complexRatJetOn_mul D Ω n
      (actual_complexRatJetOn_real D Ω n _ (hA a i)) (actual_complexRatJetOn_real D Ω n _ (hA b j)))
    (hP a b)

theorem actual_registered_Maxwell_param_rational
    (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (wp : SpaceTimeModel→ℝ→V4) (Ω : Set SpaceTimeModel) (hΩ : IsOpen Ω) (n : ℕ∞ω)
    (hU : ∀ x∈Ω,ContDiffAt ℝ n U x) (hΦ : ∀ x∈Ω,ContDiffAt ℝ n Φ x)
    (hF : ∀ i j,∀ x∈Ω,ContDiffAt ℝ n (fun y=>F y i j) x)
    (hH : ∀ i j,∀ x∈Ω,ContDiffAt ℝ n (fun y=>H y i j) x)
    (hw : ∀ a,RationalJetOn (registeredAngleDenPoly U) Ω n (fun x s=>wp x s a))
    (i j : Ix) :
    ComplexRationalJetOn (registeredAngleDenPoly U) Ω n (fun x s=>registeredParamFirstComplex U Φ F H wp x s i j) ∧
    ComplexRationalJetOn (registeredAngleDenPoly U) Ω n (fun x s=>registeredParamSecondNoAmplitude U H wp x s i j) := by
  let D := registeredAngleDenPoly U
  let χ := registeredChiParameter U
  let A : SpaceTimeModel→ℝ→R4 := fun x s=>actualRankA stationTime (wp x s) (D.eval x s)
  let Z₁ : SpaceTimeModel→ℝ→Two := fun x s a b=>F x a b-Φ x*rotatedG (U x) (s:ℂ) (H x a b)
  let Z₂ : SpaceTimeModel→ℝ→Two := fun x s a b=> -(H x a b)/(2*χ x s)
  have hχ := actual_registered_chi_ratJet U Ω n hU
  have hχi : ComplexRationalJetOn D Ω n (fun x s=>(χ x s)⁻¹) :=
    actual_complexRatJetOn_denInv D Ω n χ hχ (fun x _ s=>by
      rw [actual_registered_den_poly_eval,actual_normSq_real_denominator])
  have hχbar := actual_complexRatJetOn_conj D Ω n hχ
  have hA := actual_ratJet_rankA D Ω n (fun _=>stationTime) wp (fun _=>contDiffOn_const) hΩ hw
  have h2 : ComplexRationalJetOn D Ω n (fun _ _=>(2:ℂ)⁻¹) := by
    simpa only [Complex.ofReal_inv,Complex.ofReal_ofNat] using
      (actual_complexRatJetOn_real D Ω n _ (actual_ratJetOn_const D Ω n ((2:ℝ)⁻¹)))
  have hs : ComplexRationalJetOn D Ω n (fun _ s=>((s-1:ℝ):ℂ)) :=
    actual_complexRatJetOn_real D Ω n _ (actual_ratJetOn_sub D Ω n
      (actual_ratJetOn_parameter D Ω n) (actual_ratJetOn_const D Ω n 1))
  have HR (a b : Ix) := actual_complexRatJetOn_chart D Ω n (fun x=>H x a b) (hH a b)
  have pR := actual_complexRatJetOn_chart D Ω n Φ hΦ
  have h₁ (a b : Ix) : ComplexRationalJetOn D Ω n (fun x s=>Z₁ x s a b) := by
    have Q := actual_complexRatJetOn_sub D Ω n
      (actual_complexRatJetOn_chart D Ω n (fun x=>F x a b) (hF a b))
      (actual_complexRatJetOn_mul D Ω n pR (actual_complexRatJetOn_mul D Ω n
        (actual_complexRatJetOn_mul D Ω n hs (HR a b)) (actual_complexRatJetOn_mul D Ω n h2 hχi)))
    unfold Z₁ rotatedG
    simpa only [χ,registeredChiParameter,div_eq_mul_inv,mul_inv,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_inv,
      Complex.ofReal_ofNat] using Q
  have h₂ (a b : Ix) : ComplexRationalJetOn D Ω n (fun x s=>Z₂ x s a b) := by
    have Q := actual_complexRatJetOn_mul D Ω n
      (actual_complexRatJetOn_chart D Ω n (fun x=> -(H x a b)) (fun x hx=>(hH a b x hx).neg))
      (actual_complexRatJetOn_mul D Ω n h2 hχi)
    unfold Z₂
    simpa only [div_eq_mul_inv,mul_inv,Complex.ofReal_inv,Complex.ofReal_ofNat] using Q
  exact ⟨actual_complexRatJetOn_mul D Ω n hχbar
      (actual_complexRatJetOn_pullMatrix D Ω n A Z₁ hA h₁ i j),
    actual_complexRatJetOn_mul D Ω n hχbar (actual_complexRatJetOn_pullMatrix D Ω n A Z₂ hA h₂ i j)⟩

def registeredParamResidual (g₀ : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (wp : SpaceTimeModel→ℝ→V4) (x : SpaceTimeModel) (s : ℝ) : R4 :=
  Matrix.of (fun i j=>continuedResidual (registeredParamMetric g₀ U wp)
    (fun s=>readRealTwo (fun y=>registeredParamFirstComplex U Φ F H wp y s))
    (fun s=>readRealTwo (fun y=>registeredParamSecondNoAmplitude U H wp y s)) x i j s)

theorem actual_registered_residual_param_rational
    (g₀ : Cov2) (U Φ : SpaceTimeModel→ℂ) (F H : SpaceTimeModel→Two)
    (wp : SpaceTimeModel→ℝ→V4) (Ω : Set SpaceTimeModel) (hΩ : IsOpen Ω)
    (hU : ∀ x∈Ω,ContDiffAt ℝ ∞ U x) (hΦ : ∀ x∈Ω,ContDiffAt ℝ ∞ Φ x)
    (hF : ∀ i j,∀ x∈Ω,ContDiffAt ℝ ∞ (fun y=>F y i j) x)
    (hH : ∀ i j,∀ x∈Ω,ContDiffAt ℝ ∞ (fun y=>H y i j) x)
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun x=>g₀ x i j) Ω)
    (hgInv : ∀ i j,ContDiffOn ℝ ∞ (fun x=>((g₀ x)⁻¹) i j) Ω)
    (hg0 : ∀ x∈Ω,IsUnit (g₀ x).det)
    (hw : ∀ a,RationalJetOn (registeredAngleDenPoly U) Ω ∞ (fun x s=>wp x s a))
    (hNorm : ∀ x∈Ω,∀ s,wp x s 0=1-(registeredAngleDenPoly U).eval x s)
    (x : SpaceTimeModel) (hx : x∈Ω) (i j : Ix) :
    OverPolynomial ((registeredAngleDenPoly U).polynomial x) (fun s=>registeredParamResidual g₀ U Φ F H wp x s i j) := by
  let D := registeredAngleDenPoly U
  let g := registeredParamMetric g₀ U wp
  let F₁ : ℝ→Cov2 := fun s=>readRealTwo (fun y=>registeredParamFirstComplex U Φ F H wp y s)
  let F₂ : ℝ→Cov2 := fun s=>readRealTwo (fun y=>registeredParamSecondNoAmplitude U H wp y s)
  have hgR : ∀ i j,RationalJetOn D Ω ∞ (fun x s=>g s x i j) :=
    actual_ratJet_rankMetric D Ω ∞ g₀ (fun _=>stationTime) wp hΩ
      (fun x hx=>(actual_registered_den_poly_reg U x ∞ (hU x hx)).2.2) hg (fun _=>contDiffOn_const) hw
  have hqR : ∀ i j,RationalJetOn D Ω ∞ (fun x s=>((g s x)⁻¹) i j) :=
    actual_ratJet_rankMetricInverse D Ω ∞ g₀ (fun _=>stationTime) wp hΩ hgInv hg0
      (fun _=>contDiffOn_const) hw (fun x hx s=>by simpa [stationTime,ite_mul] using hNorm x hx s)
  have hD (m : ℕ∞ω) (hm : m≤∞) (y : SpaceTimeModel) (hy : y∈Ω) : D.reg m y :=
    actual_jetPoly_reg_mono D ∞ m y hm (actual_registered_den_poly_reg U y ∞ (hU y hy)).2.2
  have hΓ : ∀ a b c,RationalJetOn D Ω 1 (fun x s=>christoffel (g s) x a b c) :=
    actual_ratJet_Christoffel_family D Ω 1 g hΩ (hD (1+1) (by simp))
      (fun i j=>actual_ratJetOn_mono D Ω ∞ (1+1) _ (by simp) (hgR i j))
      (fun i j=>actual_ratJetOn_mono D Ω ∞ 1 _ (by simp) (hqR i j))
  have hR := actual_ratJet_Ricci_family D Ω 0 g hΩ (hD (0+1) (by simp))
    (fun a b c=>by simpa only [zero_add] using hΓ a b c) i j
  have hF₁ (i j : Ix) : OverPolynomial (D.polynomial x) (fun s=>F₁ s x i j) :=
    actual_ratJetOn_read D Ω ∞ _ x hx ((actual_registered_Maxwell_param_rational U Φ F H wp Ω hΩ ∞
      hU hΦ hF hH hw i j).1.1)
  have hF₂ (i j : Ix) : OverPolynomial (D.polynomial x) (fun s=>F₂ s x i j) :=
    actual_ratJetOn_read D Ω ∞ _ x hx ((actual_registered_Maxwell_param_rational U Φ F H wp Ω hΩ ∞
      hU hΦ hF hH hw i j).2.1)
  have hgP (i j : Ix) := actual_ratJetOn_read D Ω ∞ _ x hx (hgR i j)
  have hqP (i j : Ix) := actual_ratJetOn_read D Ω ∞ _ x hx (hqR i j)
  exact actual_rational_Ricci_residual (D.polynomial x) g F₁ F₂ x i j
    (actual_ratJetOn_read D Ω 0 _ x hx hR)
    (actual_rational_stress_slot (D.polynomial x) g F₁ x hgP hqP hF₁ i j)
    (actual_rational_stress_slot (D.polynomial x) g F₂ x hgP hqP hF₂ i j)

#print axioms actual_registered_den_poly_eval
#print axioms actual_registered_den_poly_reg
#print axioms actual_registered_Maxwell_param_rational
#print axioms actual_registered_residual_param_rational
end
end EMClassification.Tod3.StationaryTransform

