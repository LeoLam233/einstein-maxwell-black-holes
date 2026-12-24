
import C30RTod5TheSameErnstScalarsGiveTheActualContactMassAndKillingNormWithoutSeparatePotentialInputs
import C30RSeatHorizontalComplexPotential

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)}

private theorem c30rTod5ActualClockPairOfNativePull
    (F : SpaceTimeModel→SpaceTimeModel) (z u : SpaceTimeModel) (B : Cov2)
    (dF : DifferentiableAt ℝ F z) (time : fderiv ℝ F z (eAxis 0)=eAxis 0) (a : ℝ) :
    chartB (actualCoordinatePull F B) z (a • eAxis 0) u =
      a*chartB B (F z) (eAxis 0) (fderiv ℝ F z u) := by
  have axis (i : Ix4) :
      chartB (actualCoordinatePull F B) z (eAxis 0) (eAxis i) =
        chartB B (F z) (eAxis 0) (fderiv ℝ F z (eAxis i)) := by
    rw [chartB_axes,actual_coordinatePull_chartB F B z dF,time]
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change a*chartB (actualCoordinatePull F B) z (eAxis 0) u =
      a*chartB B (F z) (eAxis 0) (fderiv ℝ F z u)
  congr 1
  rw [←sum_smul_eAxis u]
  simp only [map_sum,map_smul,axis]

private theorem c30rTod5NativeTrueComplexClockGradient
    (F : SpaceTimeModel→SpaceTimeModel) (z u : SpaceTimeModel)
    (φ : SpaceTimeModel→ℂ) (Z : SpaceTimeModel→Two) (a : ℝ) (k : ℂ)
    (dF : DifferentiableAt ℝ F z) (dφ : DifferentiableAt ℝ φ (F z))
    (time : fderiv ℝ F z (eAxis 0)=eAxis 0)
    (row : iTwo (realToComplexSlot stationTime) (Z (F z))=chartPotentialOne φ (F z)) :
    let P := fun y=>a • φ (F y)+k
    fderiv ℝ (fun y=>(P y).re) z u =
      chartB (actualCoordinatePull F (readRealTwo Z)) z (a • eAxis 0) u ∧
    fderiv ℝ (fun y=>(P y).im) z u =
      chartB (actualCoordinatePull F (readImagTwo Z)) z (a • eAxis 0) u := by
  intro P
  have dp : DifferentiableAt ℝ P z := ((dφ.comp z dF).const_smul a).add_const k
  have g := ((dφ.hasFDerivAt.comp z dF.hasFDerivAt).const_smul a).add_const k
  have dr : fderiv ℝ P z u=a • c30rComplexPhysicalClockRow Z (F z) (fderiv ℝ F z u) := by
    have dP : fderiv ℝ P z=(a • (fderiv ℝ φ (F z)).comp (fderiv ℝ F z)) := g.fderiv
    rw [dP,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,c30rComplexPotentialDifferentialOnEachActualVector φ Z _ _ row]
  let V := fderiv ℝ F z u
  have cr (v : SpaceTimeModel) : Complex.reCLM (c30rComplexPhysicalClockRow Z (F z) v) =
      chartB (readRealTwo Z) (F z) (eAxis 0) v := by
    calc
      _ = ∑ i, v i • readRealTwo Z (F z) 0 i := by
        simp only [c30rComplexPhysicalClockRow,map_sum,map_smul] <;> rfl
      _ = _ := by
        conv_rhs => rw [←sum_smul_eAxis v]
        simp only [map_sum,map_smul,chartB_axes]
  have ci (v : SpaceTimeModel) : Complex.imCLM (c30rComplexPhysicalClockRow Z (F z) v) =
      chartB (readImagTwo Z) (F z) (eAxis 0) v := by
    calc
      _ = ∑ i, v i • readImagTwo Z (F z) 0 i := by
        simp only [c30rComplexPhysicalClockRow,map_sum,map_smul] <;> rfl
      _ = _ := by
        conv_rhs => rw [←sum_smul_eAxis v]
        simp only [map_sum,map_smul,chartB_axes]
  constructor
  · have H := (Complex.reCLM.hasFDerivAt.comp z dp.hasFDerivAt).fderiv
    change fderiv ℝ (fun y=>(P y).re) z = Complex.reCLM.comp (fderiv ℝ P z) at H
    rw [H,ContinuousLinearMap.comp_apply,dr,map_smul,cr V,smul_eq_mul]
    exact (c30rTod5ActualClockPairOfNativePull F z u (readRealTwo Z) dF time a).symm
  · have H := (Complex.imCLM.hasFDerivAt.comp z dp.hasFDerivAt).fderiv
    change fderiv ℝ (fun y=>(P y).im) z = Complex.imCLM.comp (fderiv ℝ P z) at H
    rw [H,ContinuousLinearMap.comp_apply,dr,map_smul,ci V,smul_eq_mul]
    exact (c30rTod5ActualClockPairOfNativePull F z u (readImagTwo Z) dF time a).symm

/-- Each scalar used by the contact gap has its own original smooth
Maxwell contraction on every real vector in the true native room.
Both real and dual rows of both fields are transported with the same
nonlinear time-affine change. At the second scalar the exact shift
is imposed on a neighborhood so its derivative is the actual one. -/
theorem c30rTod5_the_same_original_written_ernst_scalars_pay_their_four_true_native_clock_contractions
    {q : H.outside} (W : ActualAffinePhysicalBox H q)
    (Q : ActualNormalizedErnstPotentials H) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1)
    (l : SpaceTimeModel→V4) (orient : W.c30rPositive Q)
    (F : SpaceTimeModel→SpaceTimeModel) (z : SpaceTimeModel)
    (hF : DifferentiableAt ℝ F z) (time : fderiv ℝ F z (eAxis 0)=eAxis 0)
    (hx : F z∈W.dom) (χ0 : chiAngle (W.c30rU Q (F z)) (Real.arccos s)≠0)
    (fields : ActualRotationAt W.metric (W.originalErnst Q.a Q.b Q.ψ)
      (W.originalPhi Q.a Q.b) W.originalMaxwell (W.originalCorrected Q.a Q.b)
      (fun _=>l) (Real.arccos s) (F z)) :
    let t := Real.arccos s
    let a := Real.sqrt (1-s^2)
    let p := fun y=>writtenAngleQFirst (W.c30rU Q (F y)) (W.originalPhi Q.a Q.b (F y)) t
    let A := fun y=>writtenAngleQSecond (W.c30rU Q (F y)) t
    let Z₁ := W.c30rFirst Q l t
    let Z₂ := W.c30rSecond Q l t
    let R₁ := actualCoordinatePull F (readRealTwo Z₁)
    let I₁ := actualCoordinatePull F (readImagTwo Z₁)
    let R₂ := actualCoordinatePull F (readRealTwo Z₂)
    let I₂ := actualCoordinatePull F (readImagTwo Z₂)
    DifferentiableAt ℝ p z ∧ DifferentiableAt ℝ A z ∧
      ∀ u : SpaceTimeModel,
        (fderiv ℝ (fun y=>(p y).re) z u=chartB R₁ z (a • eAxis 0) u) ∧
        (fderiv ℝ (fun y=>(p y).im) z u=chartB I₁ z (a • eAxis 0) u) ∧
        (fderiv ℝ (fun y=>(A y).re) z u=chartB R₂ z (a • eAxis 0) u) ∧
        (fderiv ℝ (fun y=>(A y).im) z u=chartB I₂ z (a • eAxis 0) u) := by
  intro t a p A Z₁ Z₂ R₁ I₁ R₂ I₂
  let x := F z
  let U := W.c30rU Q
  let E := W.originalErnst Q.a Q.b Q.ψ
  let Φ := W.originalPhi Q.a Q.b
  let χ := fun y=>chiAngle (U y) t
  let φ₁ := fun y=>Φ y/χ y
  let φ₂ := fun y=>manuscriptV₂ E (sinAngle t) y/χ y
  let P₁ := fun y=>a • φ₁ (F y)+(0:ℂ)
  let P₂ := fun y=>a • φ₂ (F y)+(-(s:ℂ))
  have I := W.produces_originalRotationChart Q.o orient Q.a Q.b Q.ψ
    Q.aDeriv Q.bDeriv Q.twistDeriv Q.aFlow Q.bFlow Q.twistFlow
  have uD : ContDiffAt ℝ ∞ U x :=
    ((actual_originalU_smooth_on W.dom E I.ernst.ernstSmooth) x hx).contDiffAt (W.dom_open.mem_nhds hx)
  have pd : DifferentiableAt ℝ Φ x :=
    (I.phiSmooth.contDiffAt (W.dom_open.mem_nhds hx)).differentiableAt (by simp)
  have dχ : DifferentiableAt ℝ χ x :=
    (actual_chi_angle_contDiffAt U t x ∞ uD).differentiableAt (by simp)
  have χbase : χ x ≠ 0 := by
    change chiAngle (W.c30rU Q (F z)) (Real.arccos s) ≠ 0
    exact χ0
  have invd : DifferentiableAt ℝ (fun u : ℂ=>u⁻¹) (χ x) := differentiableAt_inv χbase
  have idχ : DifferentiableAt ℝ (fun y : SpaceTimeModel=>(χ y)⁻¹) x := invd.comp x dχ
  have p₁d : DifferentiableAt ℝ φ₁ x := by
    have g := pd.mul idχ
    change DifferentiableAt ℝ (fun y=>Φ y*(χ y)⁻¹) x at g
    simpa only [φ₁,div_eq_mul_inv] using g
  have ones : DifferentiableAt ℝ (fun _ : SpaceTimeModel => (1:ℂ)) x := by fun_prop
  have v₂d : DifferentiableAt ℝ (fun y=>manuscriptV₂ E (sinAngle t) y) x :=
    (ones.sub (uD.differentiableAt (by simp))).const_mul (-(sinAngle t))
  have p₂d : DifferentiableAt ℝ φ₂ x := by
    have g := v₂d.mul idχ
    change DifferentiableAt ℝ (fun y=>manuscriptV₂ E (sinAngle t) y*(χ y)⁻¹) x at g
    simpa only [φ₂,div_eq_mul_inv] using g
  have cc : ∀ᶠ y in 𝓝 z,χ (F y)≠0 := (dχ.continuousAt.comp hF.continuousAt).eventually_ne χbase
  have aa : Real.sin t=a := by
    have ht : Real.cos t=s := Real.cos_arccos (by linarith only [hs.1]) hs.2
    have ss : (Real.sin t)^2=1-s^2 := by
      have e := Real.sin_sq_add_cos_sq t
      rw [ht] at e
      linarith
    change _ = Real.sqrt (1-s^2)
    rw [←ss,Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi
      (Real.arccos_nonneg _) (Real.arccos_le_pi _))]
  have pEq : p =ᶠ[𝓝 z] P₁ := cc.mono (fun y hy=>by
    have e := (c30rTod5_the_same_ernst_coefficients_pay_the_real_contact_mass_and_the_shifted_killing_length
      (U (F y)) (Φ (F y)) s hs hy).2.2.1
    calc
      p y = (a:ℂ)*Φ (F y)/χ (F y) := e
      _ = P₁ y := by
        change (a:ℂ)*Φ (F y)/χ (F y)=(a:ℂ)*(Φ (F y)/χ (F y))+0
        simp only [div_eq_mul_inv,mul_assoc,add_zero])
  have AEq : A =ᶠ[𝓝 z] P₂ := cc.mono (fun y hy=>by
    have e := (c30rTod5_the_same_ernst_coefficients_pay_the_real_contact_mass_and_the_shifted_killing_length
      (U (F y)) (Φ (F y)) s hs hy).2.2.2
    have q : manuscriptV₂ E (sinAngle t) (F y) = -(a:ℂ)*(1-U (F y)) := by
      simp only [manuscriptV₂,originalW,sinAngle,aa] <;> rfl
    calc
      A y = (a:ℂ)* (-(a:ℂ)*(1-U (F y))/χ (F y)) - (s:ℂ) := e
      _ = P₂ y := by
        change (a:ℂ)*(-(a:ℂ)*(1-U (F y))/χ (F y))-(s:ℂ)=
          (a:ℂ)*(manuscriptV₂ E (sinAngle t) (F y)/χ (F y))+(-(s:ℂ))
        rw [q,sub_eq_add_neg])
  have r₁ := fields.2.1
  have r₂ := fields.2.2
  refine ⟨((p₁d.comp z hF).const_smul a |>.add_const (0:ℂ)).congr_of_eventuallyEq pEq,
    ((p₂d.comp z hF).const_smul a |>.add_const (-(s:ℂ))).congr_of_eventuallyEq AEq,?_⟩
  intro u
  obtain ⟨r₁,i₁⟩ := c30rTod5NativeTrueComplexClockGradient F z u φ₁ Z₁ a 0 hF p₁d time r₁
  obtain ⟨r₂,i₂⟩ := c30rTod5NativeTrueComplexClockGradient F z u φ₂ Z₂ a (-(s:ℂ)) hF p₂d time r₂
  have pR : (fun y=>(p y).re) =ᶠ[𝓝 z] (fun y=>(P₁ y).re) :=
    pEq.mono (fun _ h=>congrArg Complex.re h)
  have pI : (fun y=>(p y).im) =ᶠ[𝓝 z] (fun y=>(P₁ y).im) :=
    pEq.mono (fun _ h=>congrArg Complex.im h)
  have AR : (fun y=>(A y).re) =ᶠ[𝓝 z] (fun y=>(P₂ y).re) :=
    AEq.mono (fun _ h=>congrArg Complex.re h)
  have AI : (fun y=>(A y).im) =ᶠ[𝓝 z] (fun y=>(P₂ y).im) :=
    AEq.mono (fun _ h=>congrArg Complex.im h)
  rw [pR.fderiv_eq,pI.fderiv_eq,AR.fderiv_eq,AI.fderiv_eq]
  exact ⟨r₁,i₁,r₂,i₂⟩

#print axioms c30rTod5_the_same_original_written_ernst_scalars_pay_their_four_true_native_clock_contractions
end
end EMClassification.Tod4
