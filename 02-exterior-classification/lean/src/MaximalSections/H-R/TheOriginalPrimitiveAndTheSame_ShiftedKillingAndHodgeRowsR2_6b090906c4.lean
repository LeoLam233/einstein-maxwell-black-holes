
import C30RSeatHorizontalSourceMaxwell
import integration_tod3.PairedFluxActualShiftedKillingNormalRows
import integration_tod3.StationaryActualCurvFieldPhysical
import C30RTod5TheTrueNonlinearStationaryChangePreservesItsOwnKillingExteriorAndTheWholeCovectorGermR2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.StationaryPrimitive
open Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

structure C30RTod5TrueComplexMaxwellJetAt (Z : SpaceTimeModel→Two) (x : SpaceTimeModel) : Prop where
  regular : ∀ i j,DifferentiableAt ℝ (fun y=>Z y i j) x
  closed : dTwo (dChartTwo Z x)=0
  alternating : skew (Z x)

/-- The same primitive from the original box, not a newly chosen gauge:
both rotated complex fields have their genuine Hodge parts, and the
lowered Killing column of their common metric gives the shifted row. -/
theorem c30rTod5_actualBoxSuppliesItsOwnShiftedKillingAndHodgeRows
    {q : H.outside} (W : ActualAffinePhysicalBox H q)
    (Q : ActualNormalizedErnstPotentials H) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1)
    (l : SpaceTimeModel → V4) (orient : W.c30rPositive Q) (good : W.c30rPrimitive Q s l)
    (st : ∀ i, translationInvariantOn (eAxis 0) (fun x => l x i) W.dom)
    (x : SpaceTimeModel) (hx : x ∈ W.dom)
    (χ0 : chiAngle (W.c30rU Q x) (Real.arccos s) ≠ 0) :
    let t := Real.arccos s
    let P := W.c30rMetric Q l t
    let Z₁ := W.c30rFirst Q l t
    let Z₂ := W.c30rSecond Q l t
    let q₁ := writtenAngleQFirst (W.c30rU Q x) (W.originalPhi Q.a Q.b x) t
    let q₂ := writtenAngleQSecond (W.c30rU Q x) t
    (P x).det < 0 ∧
    (∀ i j, DifferentiableAt ℝ (fun y => P y i j) x) ∧
    IsWrittenSelfDual P Z₁ x ∧ IsWrittenSelfDual P Z₂ x ∧
    C30RTod5TrueComplexMaxwellJetAt Z₁ x ∧ C30RTod5TrueComplexMaxwellJetAt Z₂ x ∧
    (Real.sin t • writtenZetaExterior (writtenStationaryY P) x =
      (2:ℝ) • (q₁.re • readRealTwo Z₁ x + q₁.im • readImagTwo Z₁ x +
        q₂.re • readRealTwo Z₂ x + q₂.im • readImagTwo Z₂ x)) ∧
    (s<1 →
      let d := registeredAngleD (W.c30rU Q) t x
      let R := actualRankA stationTime (l x) d
      readRealTwo Z₂ x + q₁.re • readRealTwo Z₁ x + q₁.im • readImagTwo Z₁ x =
        (Real.sin t/2) • writtenZetaExterior (writtenStationaryY P) x +
          (Real.sin t/(2*registeredContactLambda t*d)) •
            (R.transpose*writtenZetaExterior l x*R)) := by
  intro t P Z₁ Z₂ q₁ q₂
  let E := W.originalErnst Q.a Q.b Q.ψ
  let U := W.c30rU Q
  let Φ := W.originalPhi Q.a Q.b
  let Z := W.originalMaxwell
  let B := W.originalCorrected Q.a Q.b
  let d := registeredAngleD U t
  let X := W.dom ∩ {y | d y ≠ 0}
  have ct : Real.cos t = s := Real.cos_arccos (by linarith only [hs.1]) hs.2
  have I := W.produces_originalRotationChart Q.o orient Q.a Q.b Q.ψ
    Q.aDeriv Q.bDeriv Q.twistDeriv Q.aFlow Q.bFlow Q.twistFlow
  have loc : ∀ᶠ y in 𝓝 x, y ∈ W.dom := W.dom_open.mem_nhds hx
  have hE (y : SpaceTimeModel) (hy : y ∈ W.dom) : ContDiffAt ℝ 2 E y :=
    ((I.ernst.ernstSmooth y hy).contDiffAt (W.dom_open.mem_nhds hy)).of_le (by norm_num)
  have hΦ (y : SpaceTimeModel) (hy : y ∈ W.dom) : ContDiffAt ℝ 2 Φ y :=
    ((I.phiSmooth y hy).contDiffAt (W.dom_open.mem_nhds hy)).of_le (by norm_num)
  have gD (y : SpaceTimeModel) (hy : y ∈ W.dom) (i j : Ix4) :
      DifferentiableAt ℝ (fun z => W.metric z i j) y :=
    ((I.gSmooth i j y hy).contDiffAt (W.dom_open.mem_nhds hy)).differentiableAt (by simp)
  have wD (y : SpaceTimeModel) (hy : y ∈ W.dom) (i : Ix4) :
      DifferentiableAt ℝ (fun z => l z i) y :=
    ((good.1 i y hy).contDiffAt (W.dom_open.mem_nhds hy)).differentiableAt (by simp)
  have w0 (y : SpaceTimeModel) (hy : y ∈ W.dom) : l y 0=1-d y := by
    have v := good.2.1 y hy
    change l y 0=1-actualPhysicalD H Q.a Q.b Q.ψ s (c30rOriginalBoxRead W y) at v
    change l y 0 = 1-registeredAngleD U t y
    rw [c30rRegisteredDOnPhysicalFiber W Q y hy s hs]
    exact v
  have wc (y : SpaceTimeModel) (hy : y ∈ W.dom) :
      Tod3.StationaryTransform.dOne (dChartOne (fun z => realToComplexSlot (l z)) y) =
        registeredPrimitiveTheta U B (Real.cos t) y := by
    rw [ct]
    exact good.2.2 y hy
  have uD : DifferentiableAt ℝ U x :=
    (((actual_originalU_smooth_on W.dom E I.ernst.ernstSmooth) x hx).contDiffAt loc).differentiableAt (by simp)
  have dg (i j : Ix4) : chartPartial (fun y => W.metric y i j) x 0 = 0 :=
    actual_translationInvariant_direction_zero _ _ W.dom W.dom_open (I.gStationary i j)
      (fun y hy => (gD y hy i j).differentiableWithinAt) x hx
  have dl (i : Ix4) : chartOnePartial l x 0 i = 0 :=
    actual_translationInvariant_direction_zero _ _ W.dom W.dom_open (st i)
      (fun y hy => (wD y hy i).differentiableWithinAt) x hx
  have Kread : ∀ i j,(registeredMovedKilling W.metric U Φ Z B (fun _=>l) t x i j).re =
      writtenZetaExterior (writtenStationaryY P) x i j :=
    actual_registered_movedKilling_read W.metric U Φ Z B (fun _ => l) t x χ0
      (loc.mono w0) (gD x hx) uD (wD x hx) dg dl
      ((wc x hx).trans (actual_primitiveTheta_as_angle U B t x)) (I.correctedKilling x hx)
  obtain ⟨J, hJ, hMet⟩ := I.ernst.frame x hx
  have pack := actual_registered_pair_Maxwell_from_original
    W.dom W.dom_open W.metric E Φ Z B (fun _=>l) t x hx χ0 J hJ hMet hE hΦ wD w0 wc
    I.gNeg
    (fun i j => ((I.FSmooth i j x hx).contDiffAt loc).differentiableAt (by simp))
    (fun i j => ((I.ernst.Hsmooth i j x hx).contDiffAt loc).differentiableAt (by simp))
    I.Fskew I.ernst.Hskew I.Fdual I.ernst.Hdual (I.Fclosed x hx) (I.ernst.Hclosed x hx)
    I.Fcontract I.ernst.Hcontract
  have ee : x ∈ X := ⟨hx, (Complex.normSq_pos.mpr χ0).ne'⟩
  have shape := c30rSamePhysicalRegisterHasSmoothNonsingularMetricRoom W Q s hs l orient good
  have reg (i j : Ix4) : DifferentiableAt ℝ (fun y => P y i j) x :=
    ((shape.2.1 i j x ee).contDiffAt (shape.1.mem_nhds ee)).differentiableAt (by simp)
  have N : (∑ i,stationTime i*l x i)=1-d x := by
    simpa [stationTime,ite_mul] using w0 x hx
  have rank := actual_registered_rank_Lorentz_frame (W.metric x) J stationTime (l x) (d x)
    hJ hMet (Complex.normSq_pos.mpr χ0) N
  let K := (Real.sqrt (d x) • J)*actualRankA stationTime (l x) (d x)
  have mx : P x=K.transpose*ηLorentzFour*K := rank.2
  have u : K.det≠0 := isUnit_iff_ne_zero.mp rank.1
  have neg : (P x).det<0 := by
    rw [mx, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ηLorentzFour_det]
    nlinarith only [sq_pos_of_ne_zero u]
  have Y : writtenStationaryY P = writtenKillingOne P (fun _=>eAxis 0) := by
    funext y a
    change P y 0 a = chartB P y (eAxis 0) (eAxis a)
    exact (chartB_axes _ _ _ _).symm
  have scalar := actual_registered_shiftedKilling_is_true_written_exterior
    W.metric U Φ Z B (fun _ => l) t x (I.fErnst x hx) χ0 Kread
  have alt := actual_registered_angle_alternating U Φ Z B (fun _=>l) t x (I.Fskew x hx) (I.ernst.Hskew x hx)
  refine ⟨neg,reg,pack.1.2.2.1,pack.2.2.2.1,
    ⟨pack.1.1,pack.1.2.1,alt.1⟩,⟨pack.2.1,pack.2.2.1,alt.2⟩,?_,?_⟩
  · ext i j
    rw [Y]
    exact scalar i j
  · intro sl
    let R := actualRankA stationTime (l x) (d x)
    let Θ := registeredPrimitiveTheta U B (Real.cos t)
    have eΘ : complexReMatrix (Θ x)=writtenZetaExterior l x := by
      ext i j
      have h := congrArg (fun Z : Two => (Z i j).re) (wc x hx)
      have jΘ := congrArg Complex.re (actual_realEmb_exterior l x (wD x hx) i j)
      exact h.symm.trans jΘ
    have rΘ (i j : Ix4) :
        (rankUnscaledField (fun _ => stationTime) l d Θ x i j).re =
          (R.transpose*writtenZetaExterior l x*R) i j := by
      have h := actual_rank_complex_as_real_Pull R (Θ x) i j
      change (rankUnscaledField (fun _ => stationTime) l d Θ x i j).re =
        (R.transpose*complexReMatrix (Θ x)*R) i j at h
      rw [eΘ] at h
      exact h
    have u : Real.cos t ≠ 1 := by rw [ct]; exact sl.ne
    have v : Real.cos t ≠ -1 := by rw [ct]; linarith only [hs.1]
    ext i j
    have r := actual_curvField_same_shifted_Killing W.metric U Φ Z B
      (fun _=>l) t x (I.fErnst x hx) χ0 u v Kread i j
    change (Z₂ x i j+star q₁*Z₁ x i j).re =
      (Real.sin t/2)*writtenZetaExterior (writtenStationaryY P) x i j+
        (Real.sin t/(2*registeredContactLambda t*d x)) *
          (rankUnscaledField (fun _ => stationTime) l d Θ x i j).re at r
    rw [rΘ i j] at r
    simp only [Complex.add_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
      Complex.mul_re,neg_mul,sub_neg_eq_add] at r
    change (Z₂ x i j).re+q₁.re*(Z₁ x i j).re+q₁.im*(Z₁ x i j).im =
      (Real.sin t/2)*writtenZetaExterior (writtenStationaryY P) x i j+
        (Real.sin t/(2*registeredContactLambda t*d x)) *
          (R.transpose*writtenZetaExterior l x*R) i j
    linarith only [r]

#print axioms c30rTod5_actualBoxSuppliesItsOwnShiftedKillingAndHodgeRows
end
end EMClassification.Tod4
