
import C30RTod5TheOriginalPrimitiveAndTheSameElectrovacFieldsPayTheirShiftedKillingAndHodgeRowsR2
import C30RSeatHorizontalMaxwellEnergy

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.RestHarmonic
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

private theorem c30rTod5WrittenKillingTwoConstantClockScale
    (g : Cov2) (x : SpaceTimeModel) (a : ℝ)
    (dg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) :
    writtenKillingTwo g (fun _ => a • eAxis 0) x =
      a • writtenZetaExterior (writtenStationaryY g) x := by
  have eq : writtenKillingOne g (fun _=>a • eAxis 0) = fun y i => a*g y 0 i := by
    funext y i
    change chartB g y (a • eAxis 0) (eAxis i) = a*g y 0 i
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, chartB_axes]
  have d (i j : Ix4) :
      chartPartial (fun y=>a*g y 0 j) x i =
        a*chartPartial (fun y=>g y 0 j) x i := by
    unfold chartPartial
    rw [((dg 0 j).hasFDerivAt.const_mul a).fderiv]
    rfl
  ext i j
  change chartPartial (fun y=>writtenKillingOne g (fun _=>a • eAxis 0) y j) x i -
      chartPartial (fun y=>writtenKillingOne g (fun _=>a • eAxis 0) y i) x j =
    a*(chartPartial (fun y=>g y 0 j) x i-chartPartial (fun y=>g y 0 i) x j)
  rw [eq,d i j,d j i]
  ring

/-- The actual rechart of the very gauge used in the sharp equation
does not regard the sign of the native chart as an orientation
hypothesis. It uses the Jacobian of that physical rechart, not the
determinant of an unrelated orthonormal frame. Both signed Hodge
matrices and every component of the same lowered Killing two-form
are attached to the unchanged rank metric germ. -/
theorem c30rTod5_the_same_native_rank_metric_gets_its_original_shifted_killing_equation_at_the_true_parameter
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (z : SpaceTimeModel)
    (hz : c30rInsideSource H p z) (f0 : c30rOriginalF H (c30rSourceRoom D p z)<1)
    {q : H.outside} (W : ActualAffinePhysicalBox H q) (l : SpaceTimeModel→V4)
    (F : SpaceTimeModel→SpaceTimeModel)
    (orient : W.c30rPositive Q) (good : W.c30rPrimitive Q s l)
    (st : ∀ i, translationInvariantOn (eAxis 0) (fun y => l y i) W.dom)
    (fs : ContDiffAt ℝ ∞ F z) (jac : IsUnit (actualChartJacobian F z).det)
    (time : ∀ (x : SpaceTimeModel) (t : ℝ), F (x+t • eAxis 0)=F x+t • eAxis 0)
    (phys : ∀ᶠ x in 𝓝 z,F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x) :
    let x := F z
    let t := Real.arccos s
    let a := Real.sqrt (1-s^2)
    let A := c30rSourceRankField D Q p s (c30rReadOne F l)
    let Z₁ := W.c30rFirst Q l t
    let Z₂ := W.c30rSecond Q l t
    let R₁ := actualCoordinatePull F (readRealTwo Z₁)
    let R₂ := actualCoordinatePull F (readRealTwo Z₂)
    let q₁ := writtenAngleQFirst (W.c30rU Q x) (W.originalPhi Q.a Q.b x) t
    let q₂ := writtenAngleQSecond (W.c30rU Q x) t
    let ε := c30rOrientationOfFrame (actualChartJacobian F z)
    let B₁ := physicalPointDual (A z) (R₁ z) ε
    let B₂ := physicalPointDual (A z) (R₂ z) ε
    (A z).det<0 ∧ (ε=1 ∨ ε= -1) ∧ 0<ε*(actualChartJacobian F z).det ∧
    B₁=actualCoordinatePull F (readImagTwo Z₁) z ∧
    B₂=actualCoordinatePull F (readImagTwo Z₂) z ∧
    (writtenKillingTwo A (fun _=>a • eAxis 0) z =
      (2:ℝ) • (q₁.re • R₁ z + q₁.im • B₁ + q₂.re • R₂ z + q₂.im • B₂)) ∧
    (s<1 →
      let δ := c30rOriginalActiveD D Q p s z
      let u := c30rReadOne F l
      let R := actualRankA stationTime (u z) δ
      R₂ z + q₁.re • R₁ z + q₁.im • B₁ =
        (a/2) • writtenZetaExterior (writtenStationaryY A) z +
          (a/(2*c30rSourceLambda s*δ)) • (R.transpose*writtenZetaExterior u z*R)) := by
  intro x t a A Z₁ Z₂ R₁ R₂ q₁ q₂ ε B₁ B₂
  let J := actualChartJacobian F z
  let P := W.c30rMetric Q l t
  let d := registeredAngleD (W.c30rU Q) t
  have h2 : ContDiffAt ℝ 2 F z := fs.of_le (by norm_num)
  have h1 : DifferentiableAt ℝ F z := h2.differentiableAt (by norm_num)
  have orig := phys.self_of_nhds
  have d0 := c30rPhysicalDenominator_interval_floor Q s hs.1 hs.2 _
    (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q _ f0)
  have δ : 0 < actualPhysicalD H Q.a Q.b Q.ψ s (c30rSourceRoom D p z) :=
    (sq_pos_of_pos d0.1).trans_le d0.2.2.1
  have dEq : d x = actualPhysicalD H Q.a Q.b Q.ψ s (c30rSourceRoom D p z) :=
    (c30rRegisteredDOnPhysicalFiber W Q x orig.1 s hs).trans
      (congrArg (actualPhysicalD H Q.a Q.b Q.ψ s) orig.2)
  have χ0 : chiAngle (W.c30rU Q x) t ≠ 0 := by
    intro zero
    rw [← dEq] at δ
    change 0 < Complex.normSq (chiAngle (W.c30rU Q x) t) at δ
    rw [zero, map_zero] at δ
    exact lt_irrefl _ δ
  obtain ⟨neg, dp, dual₁, dual₂, _, _, eqK, eqC⟩ :=
    c30rTod5_actualBoxSuppliesItsOwnShiftedKillingAndHodgeRows W Q s hs l orient good st x orig.1 χ0
  have eqg : A =ᶠ[𝓝 z] actualCoordinatePull F P :=
    c30rRankGermIsPullOfRegisteredElectrovac D Q p s hs z hz W l F fs time phys
  have nJ : J.det ≠ 0 := isUnit_iff_ne_zero.mp jac
  have A0 : A z = J.transpose*P x*J := eqg.self_of_nhds
  have ng : (A z).det<0 := by
    rw [A0, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    nlinarith only [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero nJ) neg]
  have es : ε=1 ∨ ε= -1 := by
    by_cases e : 0<J.det
    · exact Or.inl (if_pos e)
    · exact Or.inr (if_neg e)
  have ej : 0<ε*J.det := by
    change 0<(if 0<J.det then (1:ℝ) else -1)*J.det
    by_cases e : 0<J.det
    · simpa only [e,if_true,one_mul] using e
    · rw [if_neg e,neg_one_mul,neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt e) nJ
  have imag (Z : SpaceTimeModel→Two) (u : IsWrittenSelfDual P Z x) :
      physicalPointDual (A z) (actualCoordinatePull F (readRealTwo Z) z) ε =
        actualCoordinatePull F (readImagTwo Z) z := by
    have h := physicalPointDual_covariant (P x) (A z) (readRealTwo Z x)
      (actualCoordinatePull F (readRealTwo Z) z) J ε 1 es (Or.inl rfl)
      neg ng A0 rfl (by simpa only [mul_one] using ej)
    rw [h]
    have ζ : physicalPointDual (P x) (readRealTwo Z x) 1=readImagTwo Z x := by
      ext i j
      rw [physicalPointDual_eq_coord P (readRealTwo Z) x 1 i j, one_mul, u.1]
    rw [ζ]
    rfl
  have B₁r : B₁=actualCoordinatePull F (readImagTwo Z₁) z := imag Z₁ dual₁
  have B₂r : B₂=actualCoordinatePull F (readImagTwo Z₂) z := imag Z₂ dual₂
  have dA (i j : Ix4) : DifferentiableAt ℝ (fun y=>A y i j) z := by
    let Jf := actualChartJacobian F
    let Pf := fun y=>P (F y)
    have jt (a b : Ix4) : DifferentiableAt ℝ (fun y=>(Jf y).transpose a b) z :=
      actual_chartJacobian_slot_C2 F z h2 b a
    have jf (a b : Ix4) := actual_chartJacobian_slot_C2 F z h2 a b
    have pg (a b : Ix4) : DifferentiableAt ℝ (fun y=>Pf y a b) z := (dp a b).comp z h1
    have dP := actual_matrixChartDiff_mul _ Jf z
      (actual_matrixChartDiff_mul (fun y=>(Jf y).transpose) Pf z jt pg) jf i j
    exact dP.congr_of_eventuallyEq
      (eqg.mono (fun _ hh=>congrArg (fun U : R4=>U i j) hh))
  have sineq : Real.sin t=a := by
    have ct : Real.cos t=s := Real.cos_arccos (by linarith only [hs.1]) hs.2
    have sq : (Real.sin t)^2 = 1-s^2 := by
      have h := Real.sin_sq_add_cos_sq t
      rw [ct] at h
      linarith
    change _ = Real.sqrt (1-s^2)
    rw [←sq, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi
      (Real.arccos_nonneg _) (Real.arccos_le_pi _))]
  have eK := c30rActualKillingExteriorOfStationaryPull F P A z h2 dp time eqg
  refine ⟨ng,es,ej,B₁r,B₂r,?_,?_⟩
  · rw [c30rTod5WrittenKillingTwoConstantClockScale A z a dA, ←sineq, eK, B₁r, B₂r]
    have C := congrArg (fun U : R4=>J.transpose*U*J) eqK
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul] at C
    exact C
  · intro sl
    let u := c30rReadOne F l
    let δ₀ := c30rOriginalActiveD D Q p s z
    let R := actualRankA stationTime (u z) δ₀
    let K := actualRankA stationTime (l x) (d x)
    let curl := writtenZetaExterior l x
    have lD (i : Ix4) : DifferentiableAt ℝ (fun y=>l y i) x :=
      ((good.1 i x orig.1).contDiffAt (W.dom_open.mem_nhds orig.1)).differentiableAt (by simp)
    have du : writtenZetaExterior u z = J.transpose*curl*J :=
      c30rActualExteriorOfReadOne F l z h2 lD
    have d₀ : d x=δ₀ := dEq
    have turn : J*R=K*J := by
      change J*actualRankA stationTime (u z) δ₀=
        actualRankA stationTime (l x) (d x)*J
      rw [←d₀]
      exact c30rRankChartChange J stationTime (u z) (l x) (d x)
        (c30rReadStationTime F z h1 (c30rTimeAffineClockColumn F time z h1))
        (c30rReadOne_matrix F l z h1)
    have curls : J.transpose*(K.transpose*curl*K)*J =
        R.transpose*writtenZetaExterior u z*R := by
      calc
        _ = (K*J).transpose*curl*(K*J) := by
          simp only [Matrix.transpose_mul,Matrix.mul_assoc]
        _ = (J*R).transpose*curl*(J*R) := by rw [turn]
        _ = _ := by rw [du]; simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    have C := congrArg (fun U : R4=>J.transpose*U*J) (eqC sl)
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul] at C
    change R₂ z+q₁.re • R₁ z+q₁.im • actualCoordinatePull F (readImagTwo Z₁) z =
      (Real.sin t/2) • actualCoordinatePull F (writtenZetaExterior (writtenStationaryY P)) z+
        (Real.sin t/(2*registeredContactLambda t*d x)) •
          (J.transpose*(K.transpose*curl*K)*J) at C
    have lam : registeredContactLambda t=c30rSourceLambda s := by
      unfold registeredContactLambda c30rSourceLambda
      rw [show Real.cos t=s from Real.cos_arccos (by linarith only [hs.1]) hs.2]
    rw [←B₁r,sineq,←eK,lam,d₀,curls] at C
    exact C

#print axioms c30rTod5_the_same_native_rank_metric_gets_its_original_shifted_killing_equation_at_the_true_parameter
end
end EMClassification.Tod4
