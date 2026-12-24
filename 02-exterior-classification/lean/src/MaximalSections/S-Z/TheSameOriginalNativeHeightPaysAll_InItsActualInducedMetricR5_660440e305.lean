
import C30RTod5TheSameFourOriginalMaxwellRowsPayTheirActualCyclicFluxOnTheUnchangedNativeHeightR3
import C30RTod5TheTruePhysicalMaxwellFrameReadsTheOriginalSignedCyclicDensitiesOfBothFieldsR3
import C30RTod5TheActualNativeCyclicFluxDefinesItsOwnDifferentiablePhysicalFieldAndContactSourceR5
import C30RTod5TheTrueNativeRankOfTheSameHeightReadsItsOneShiftedKillingEquationWithItsPhysicalOrientationR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic
open Tod3.PairedGeometry Tod3.SwitchedFlux
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

attribute [local irreducible] chartB c30rSourceRankField c30rTrueRankedNormal
  c30rNativeHorizontalGraphColumn c30rTrueInducedHorizontalGram c30rTrueHorizontalCurvature
  c30rGenuineHorizontalShift physicalPointDual actualPairElectricWritten actualPairMagneticWritten
  c30rTod5ActualCyclicFluxField

/-- The three divergence terms required by contact come from the
actual two native Maxwell fields on the same original sharp graph.
The coordinate vector fields are defined by their physical cyclic
fluxes and equal the true measured E₂, E₁ and B₁ in the same frame.
The derivative is taken in the original h, not a separately chosen
metric or an artificially flattened height. -/
theorem c30rTod5_the_same_original_native_height_pays_all_three_intrinsic_Maxwell_divergences
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1)
    (w : SpaceModel→ℝ) (b : SpaceModel) (wd : ContDiffAt ℝ 2 w b)
    (hz : c30rInsideSource H p (c30rHeightPoint w b))
    (hf : c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp : 0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s)
      (c30rHeightSlope w) (c30rHeightPoint w b))
    {q : H.outside} (W : ActualAffinePhysicalBox H q) (l : SpaceTimeModel→V4)
    (F : SpaceTimeModel→SpaceTimeModel) (orient : W.c30rPositive Q) (good : W.c30rPrimitive Q s l)
    (st : ∀ i,translationInvariantOn (eAxis 0) (fun y=>l y i) W.dom)
    (fs : ContDiffAt ℝ ∞ F (c30rHeightPoint w b))
    (jac : IsUnit (actualChartJacobian F (c30rHeightPoint w b)).det)
    (time : ∀ (y : SpaceTimeModel) (t : ℝ),F (y+t • eAxis 0)=F y+t • eAxis 0)
    (phys : ∀ᶠ y in 𝓝 (c30rHeightPoint w b),
      F y∈W.dom ∧ c30rOriginalBoxRead W (F y)=c30rSourceRoom D p y)
    (C : (Matrix Ix3 Ix3 ℝ)) (hC : IsUnit C.det) :
    let z := c30rHeightPoint w b
    let t := Real.arccos s
    let v := c30rReadOne F l
    let A := c30rSourceRankField D Q p s v
    let n := c30rTrueRankedNormal D Q p s v (c30rHeightSlope w) z
    let e := fun i y=>c30rNativeHorizontalGraphColumn D Q p s v w y i
    let h := c30rTrueInducedHorizontalGram D Q p s w
    let T : Ix4→SpaceTimeModel := Fin.cases n (fun i=>∑ j,C j i • e j z)
    let J := (normFrameRows T).transpose
    let ε := c30rOrientationOfFrame (actualChartJacobian F z)
    let Z₁ := W.c30rFirst Q l t
    let Z₂ := W.c30rSecond Q l t
    let R₁ := actualCoordinatePull F (readRealTwo Z₁)
    let I₁ := actualCoordinatePull F (readImagTwo Z₁)
    let R₂ := actualCoordinatePull F (readRealTwo Z₂)
    let I₂ := actualCoordinatePull F (readImagTwo Z₂)
    let p₁ := fun y=>writtenAngleQFirst (W.c30rU Q (F y)) (W.originalPhi Q.a Q.b (F y)) t
    let p₂ := fun y=>writtenAngleQSecond (W.c30rU Q (F y)) t
    let ρs := fun y=>ε*actualHorizontalChartDensity h y
    let U (B : Cov2) (y : SpaceModel) (i : Ix3) :=
      chartB B (c30rHeightPoint w y) (e (horizontalCyclicFirst i) (c30rHeightPoint w y))
        (e (horizontalCyclicSecond i) (c30rHeightPoint w y))
    let E := c30rTod5ActualCyclicFluxField ρs 1 (U I₂)
    let E₁ := c30rTod5ActualCyclicFluxField ρs 1 (U I₁)
    let B₁ := c30rTod5ActualCyclicFluxField ρs (-1) (U R₁)
    let B := c30rTod5ActualCyclicFluxField ρs (-1) (U R₂)
    let Ω := c30rTrueHorizontalCurvature D Q p s w b
    let c := c30rAxialTrueTwist (C.transpose*Ω*C)
    let d (f : SpaceTimeModel→ℝ) := C.transpose *ᵥ (fun i=>fderiv ℝ f z (e i z))
    (C.transpose*h b*C=1) →
    (∀ i j,chartB A z (T i) (T j)=normDFrame i j) →
    0<ε*J.det →
    E b=C *ᵥ actualPairElectricWritten R₂ z J ∧
    E₁ b=C *ᵥ actualPairElectricWritten R₁ z J ∧
    B₁ b=C *ᵥ actualPairMagneticWritten A R₁ z J ε ∧
    B b=C *ᵥ actualPairMagneticWritten A R₂ z J ε ∧
    (∀ i,DifferentiableAt ℝ (fun y=>E y i) b ∧ DifferentiableAt ℝ (fun y=>E₁ y i) b ∧
      DifferentiableAt ℝ (fun y=>B₁ y i) b ∧ DifferentiableAt ℝ (fun y=>B y i) b) ∧
    actualHorizontalIntrinsicDivergence h E b=dot3 c (d (fun y=>(p₂ y).im)) ∧
    actualHorizontalIntrinsicDivergence h E₁ b=dot3 c (d (fun y=>(p₁ y).im)) ∧
    actualHorizontalIntrinsicDivergence h B₁ b= -dot3 c (d (fun y=>(p₁ y).re)) := by
  intro z t v A n e h T J ε Z₁ Z₂ R₁ I₁ R₂ I₂ p₁ p₂ ρs U E E₁ B₁ B Ω c d gram ortho oe
  let a := Real.sqrt (1-s^2)
  let Y := a • eAxis 0
  let S := C⁻¹
  let N := c30rOriginalMeasuredGraphLapse D Q p s w b
  let X := c30rGenuineHorizontalShift D Q p s w b
  let L := c30rSourceL D Q p s
  let I := c30rHeightPoint w
  let g := c30rSourceMetric D p
  let C0 := c30rTrueLiftVerticalCoefficient D Q p s v w
  let x := F z
  let χ := fun y=>chiAngle (W.c30rU Q y) t
  have sc : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  have invS : IsUnit S.det := by
    rw [show S=C⁻¹ from rfl,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact hC.inv
  have iS : S⁻¹=C := by
    calc
      _ = S⁻¹*(S*C) := by rw [show S*C=1 from Matrix.nonsing_inv_mul C hC,Matrix.mul_one]
      _ = (S⁻¹*S)*C := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul S invS,Matrix.one_mul]
  have cp (i j : Ix3) : (e j z) i.succ=(1:Matrix Ix3 Ix3 ℝ) i j := by
    have read : e j z=eAxis j.succ+C0 j z • eAxis 0 :=
      c30rHorizontalBasisHasTheTrueVerticalCoefficient D Q p s v w z j
    have eq := congrArg (fun u : SpaceTimeModel=>u i.succ) read
    have slot : (eAxis j.succ+C0 j z • eAxis 0) i.succ=(1:Matrix Ix3 Ix3 ℝ) i j := by
      change (if i.succ=j.succ then (1:ℝ) else 0)+C0 j z*(if i.succ=0 then 1 else 0)=_
      simp only [Fin.succ_inj,Fin.succ_ne_zero,ite_false,mul_zero,add_zero,Matrix.one_apply]
    exact eq.trans slot
  obtain ⟨norm,vd,vt⟩ := c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s z W l good st F fs time phys
  have geom := c30rPhysicalGeneratorDecomposesWithTheOriginalHorizontalShift D Q p s sc v w b hz hf
    norm.self_of_nhds hp
  have split : Y=N • n+∑ i,(S *ᵥ X) i • (∑ j,C j i • e j z) := by
    have h := c30rOrthonormalizingABasisChangesTheShiftByItsTrueInverse S invS (fun i=>e i z) X
    rw [iS] at h
    rw [h]
    exact geom
  have ap : 0<a := Real.sqrt_pos.mpr (by
    nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0<1+s by linarith only [hs.1])])
  have Lp : 0<L z := c30rTrueGlobalLPositive Q s sc _ hf
  have Np : 0<N := div_pos (mul_pos ap (Real.rpow_pos_of_pos Lp _))
    (mul_pos Lp (Real.sqrt_pos.mpr hp))
  obtain ⟨Ydet,eps,_,ib₁,ib₂,_,_⟩ :=
    c30rTod5_the_same_native_rank_metric_gets_its_original_shifted_killing_equation_at_the_true_parameter
      D Q p s sc z hz hf W l F orient good st fs jac time phys
  obtain ⟨_,al₁,al₂,_⟩ := c30rOriginalSourceRicciContainsItsOwnRegisteredTwoForms
    D Q p s sc z hz hf W l F orient good fs jac time phys
  have den := c30rPhysicalDenominator_interval_floor Q s sc.1 sc.2 _
    (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q _ hf)
  have dx : 0<registeredAngleD (W.c30rU Q) t x := by
    rw [c30rRegisteredDOnPhysicalFiber W Q x phys.self_of_nhds.1 s sc,phys.self_of_nhds.2]
    exact (sq_pos_of_pos den.1).trans_le den.2.2.1
  have χ0 : χ x≠0 := by
    intro h
    change 0<Complex.normSq (χ x) at dx
    rw [h,map_zero] at dx
    exact lt_irrefl _ dx
  obtain ⟨r₁,i₁,r₂,i₂⟩ := c30rTod5_the_same_registered_electrovac_room_gives_all_four_real_closed_native_books
    W Q s sc l orient good st F z (fs.of_le (by norm_num)) phys.self_of_nhds.1 χ0
  obtain ⟨fR₁,fI₁,fR₂,fI₂⟩ :=
    c30rTod5_the_original_four_Maxwell_potentials_pay_their_same_native_height_cyclic_flux D Q p s hs w b wd
      hz hf W l F orient good st fs time phys
  have sp : c30rSpatialProjection z=b := c30rHeightPoint_spatial w b
  have dd : DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z) :=
    sp.symm ▸ (wd.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have dI : DifferentiableAt ℝ I b :=
    actualAxisRepack.symm.toContinuousLinearMap.differentiableAt.comp b
      ((wd.differentiableAt (by norm_num)).prodMk differentiableAt_id)
  have ed (i : Ix3) : DifferentiableAt ℝ (e i) z := by
    have xi := (c30rTrueVerticalCoefficientJets D Q p s sc w z hz hf dd v vd vt i).1
    have eR : e i=fun y=>eAxis i.succ+C0 i y • eAxis 0 :=
      funext (fun y=>c30rHorizontalBasisHasTheTrueVerticalCoefficient D Q p s v w y i)
    rw [eR]
    exact (differentiableAt_const _).add (xi.smul (differentiableAt_const _))
  have dU (B : Cov2) (hB : C30RTod5TrueClosedChartTwoAt B z) (i : Ix3) :
      DifferentiableAt ℝ (fun y=>U B y i) b := by
    let row : SpaceTimeModel→ℝ := fun y=>
      chartB B y (e (horizontalCyclicFirst i) y) (e (horizontalCyclicSecond i) y)
    have drow : DifferentiableAt ℝ row z :=
      (hB.regular.clm_apply (ed (horizontalCyclicFirst i))).clm_apply (ed (horizontalCyclicSecond i))
    change DifferentiableAt ℝ (row∘I) b
    exact drow.comp b dI
  have g₀ := wd.differentiableAt (by norm_num)
  have Hp : 0<(h b).det :=
    (c30rTruePhysicalHorizontalVolumeOnActualGraph D Q p s sc w b g₀ hz hf hp).1
  have Hd := c30rTrueHorizontalGramDifferentiable D Q p s sc w b wd hz hf hp
  have Hs : ∀ᶠ y in 𝓝 b,(h y).transpose=h y :=
    Eventually.of_forall (c30rTrueHorizontalGramSymmetric D Q p s w)
  have normal₁ := c30rTod5_the_same_native_oriented_tetrad_reads_both_physical_cyclic_densities
    A R₁ z n (fun i=>e i z) (h b) C a N (S *ᵥ X) ε eps ap Np hC gram Ydet al₁ cp ortho oe split
  have normal₂ := c30rTod5_the_same_native_oriented_tetrad_reads_both_physical_cyclic_densities
    A R₂ z n (fun i=>e i z) (h b) C a N (S *ᵥ X) ε eps ap Np hC gram Ydet al₂ cp ortho oe split
  have signed : S.det=ε*actualHorizontalChartDensity h b := normal₁.1
  have signedRaw : S.det=ρs b := normal₁.1
  have sameAt (B D : Cov2) (read : B z=D z) (u v : SpaceTimeModel) :
      chartB B z u v=chartB D z u v := by
    simp only [chartB_eval,read]
  have cof : C*S=1 := Matrix.mul_nonsing_inv C hC
  have altΩ : Ω.transpose= -Ω := by
    ext i j
    exact c30rTrueHorizontalCurvatureSkew D Q p s w b j i
  have inh : (C.transpose*Ω*C).transpose= -(C.transpose*Ω*C) := by
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,altΩ,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  have curv : Ω=S.transpose*horizontalVolumeMatrix c*S := by
    calc
      _ = (C*S).transpose*Ω*(C*S) := by rw [cof,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
      _ = S.transpose*(C.transpose*Ω*C)*S := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = _ := congrArg (fun P : (Matrix Ix3 Ix3 ℝ)=>S.transpose*P*S) (c30rSkewIsItsTrueAxialMatrix _ inh)
  have volcyc (W : V3) (i : Ix3) :
      horizontalVolumeMatrix W (horizontalCyclicFirst i) (horizontalCyclicSecond i)=W i := by
    fin_cases i <;> rfl
  have re₁ (i : Ix3) : U R₁ b i=(-1:ℝ)*(S.det*((S⁻¹ *ᵥ actualPairMagneticWritten A R₁ z J ε) i)) := by
    have h := congrArg (fun P : (Matrix Ix3 Ix3 ℝ)=>P (horizontalCyclicFirst i) (horizontalCyclicSecond i)) normal₁.2.1
    change U R₁ b i=-(ρs b*horizontalVolumeMatrix (C *ᵥ actualPairMagneticWritten A R₁ z J ε)
      (horizontalCyclicFirst i) (horizontalCyclicSecond i)) at h
    rw [volcyc,←signedRaw,←iS] at h
    simpa only [neg_one_mul] using h
  have im₁ (i : Ix3) : U I₁ b i=(1:ℝ)*(S.det*((S⁻¹ *ᵥ actualPairElectricWritten R₁ z J) i)) := by
    have h := congrArg (fun P : (Matrix Ix3 Ix3 ℝ)=>P (horizontalCyclicFirst i) (horizontalCyclicSecond i)) normal₁.2.2
    change chartB (fun y=>physicalPointDual (A y) (R₁ y) ε) z
      (e (horizontalCyclicFirst i) z) (e (horizontalCyclicSecond i) z)=
        ρs b*horizontalVolumeMatrix (C *ᵥ actualPairElectricWritten R₁ z J)
          (horizontalCyclicFirst i) (horizontalCyclicSecond i) at h
    let Bdual : Cov2 := fun y=>physicalPointDual (A y) (R₁ y) ε
    have point : Bdual z=I₁ z := ib₁
    change chartB Bdual z (e (horizontalCyclicFirst i) z) (e (horizontalCyclicSecond i) z)=_ at h
    have read := sameAt Bdual I₁ point (e (horizontalCyclicFirst i) z) (e (horizontalCyclicSecond i) z)
    rw [read,volcyc,←signedRaw,←iS] at h
    simpa only [one_mul,U] using h
  have re₂ (i : Ix3) : U R₂ b i=(-1:ℝ)*(S.det*((S⁻¹ *ᵥ actualPairMagneticWritten A R₂ z J ε) i)) := by
    have h := congrArg (fun P : (Matrix Ix3 Ix3 ℝ)=>P (horizontalCyclicFirst i) (horizontalCyclicSecond i)) normal₂.2.1
    change U R₂ b i=-(ρs b*horizontalVolumeMatrix (C *ᵥ actualPairMagneticWritten A R₂ z J ε)
      (horizontalCyclicFirst i) (horizontalCyclicSecond i)) at h
    rw [volcyc,←signedRaw,←iS] at h
    simpa only [neg_one_mul] using h
  have im₂ (i : Ix3) : U I₂ b i=(1:ℝ)*(S.det*((S⁻¹ *ᵥ actualPairElectricWritten R₂ z J) i)) := by
    have h := congrArg (fun P : (Matrix Ix3 Ix3 ℝ)=>P (horizontalCyclicFirst i) (horizontalCyclicSecond i)) normal₂.2.2
    change chartB (fun y=>physicalPointDual (A y) (R₂ y) ε) z
      (e (horizontalCyclicFirst i) z) (e (horizontalCyclicSecond i) z)=
        ρs b*horizontalVolumeMatrix (C *ᵥ actualPairElectricWritten R₂ z J)
          (horizontalCyclicFirst i) (horizontalCyclicSecond i) at h
    let Bdual : Cov2 := fun y=>physicalPointDual (A y) (R₂ y) ε
    have point : Bdual z=I₂ z := ib₂
    change chartB Bdual z (e (horizontalCyclicFirst i) z) (e (horizontalCyclicSecond i) z)=_ at h
    have read := sameAt Bdual I₂ point (e (horizontalCyclicFirst i) z) (e (horizontalCyclicSecond i) z)
    rw [read,volcyc,←signedRaw,←iS] at h
    simpa only [one_mul,U] using h
  have field (P : Cov2) (f : SpaceTimeModel→ℝ) (V : V3) (σ : ℝ)
      (ss : σ=1 ∨ σ= -1) (tc : C30RTod5TrueClosedChartTwoAt P z)
      (law : (∑ i : Ix3, fderiv ℝ (fun y=>U P y i) b (horizontalSpatialAxis i)) =
        ∑ i : Ix3,Ω (horizontalCyclicFirst i) (horizontalCyclicSecond i)*fderiv ℝ f z (e i z))
      (pp : ∀ i,U P b i=σ*(S.det*((S⁻¹ *ᵥ V) i))) :
      let Z := c30rTod5ActualCyclicFluxField ρs σ (U P)
      (∀ i,DifferentiableAt ℝ (fun y=>Z y i) b) ∧ Z b=C *ᵥ V ∧
        actualHorizontalIntrinsicDivergence h Z b=σ*dot3 c (d f) := by
    intro Z
    have a' := c30rTod5_the_actual_Maxwell_cyclic_flux_pays_its_own_physical_field_differential_and_divergence
      h (U P) b ε σ eps ss S (fun i=>fderiv ℝ f z (e i z)) c V Ω
      invS signed Hp Hd Hs (dU P tc) curv law pp
    simpa only [iS,d] using a'
  obtain ⟨eD,eV,eF⟩ := field I₂ (fun y=>(p₂ y).im) (actualPairElectricWritten R₂ z J) 1 (Or.inl rfl) i₂ fI₂ im₂
  obtain ⟨e₁D,e₁V,e₁F⟩ := field I₁ (fun y=>(p₁ y).im) (actualPairElectricWritten R₁ z J) 1 (Or.inl rfl) i₁ fI₁ im₁
  obtain ⟨b₁D,b₁V,b₁F⟩ := field R₁ (fun y=>(p₁ y).re) (actualPairMagneticWritten A R₁ z J ε) (-1) (Or.inr rfl) r₁ fR₁ re₁
  obtain ⟨bD,bV,_⟩ := field R₂ (fun y=>(p₂ y).re) (actualPairMagneticWritten A R₂ z J ε) (-1) (Or.inr rfl) r₂ fR₂ re₂
  exact ⟨eV,e₁V,b₁V,bV,fun i=>⟨eD i,e₁D i,b₁D i,bD i⟩,
    by simpa only [one_mul] using eF,by simpa only [one_mul] using e₁F,
    by simpa only [neg_one_mul] using b₁F⟩

#print axioms c30rTod5_the_same_original_native_height_pays_all_three_intrinsic_Maxwell_divergences
end
end EMClassification.Tod4
