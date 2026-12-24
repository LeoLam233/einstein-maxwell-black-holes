
import C30RTod5TheUnflattenedActualGraphReadsTheStationaryClosedTwoFormFluxWithItsTrueBracketR3
import C30RTod5TheSameActualNativeErnstScalarsDifferentiateToTheirOwnFourPhysicalKillingRowsR5
import C30RSeatHorizontalElectrovacBracket

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- The actual same positive-parameter height pays the cyclic flux
of each of the two fields and its dual in its own native stationary
product. The defect term is the actual bracket times the derivative
of that same field's potential, not an assigned horizontal current. -/
theorem c30rTod5_the_original_four_Maxwell_potentials_pay_their_same_native_height_cyclic_flux
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1)
    (w : SpaceModel→ℝ) (b : SpaceModel) (wd : ContDiffAt ℝ 2 w b)
    (hz : c30rInsideSource H p (c30rHeightPoint w b))
    (hf : c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    {q : H.outside} (W : ActualAffinePhysicalBox H q) (l : SpaceTimeModel→V4)
    (F : SpaceTimeModel→SpaceTimeModel) (orient : W.c30rPositive Q) (good : W.c30rPrimitive Q s l)
    (st : ∀ i, translationInvariantOn (eAxis 0) (fun y=>l y i) W.dom)
    (fs : ContDiffAt ℝ ∞ F (c30rHeightPoint w b))
    (time : ∀ (y : SpaceTimeModel) (t : ℝ), F (y+t • eAxis 0)=F y+t • eAxis 0)
    (phys : ∀ᶠ y in 𝓝 (c30rHeightPoint w b),
      F y∈W.dom ∧ c30rOriginalBoxRead W (F y)=c30rSourceRoom D p y) :
    let z := c30rHeightPoint w b
    let t := Real.arccos s
    let v := c30rReadOne F l
    let E := fun i y=>c30rNativeHorizontalGraphColumn D Q p s v w y i
    let Ω := c30rTrueHorizontalCurvature D Q p s w b
    let p₁ := fun y=>writtenAngleQFirst (W.c30rU Q (F y)) (W.originalPhi Q.a Q.b (F y)) t
    let p₂ := fun y=>writtenAngleQSecond (W.c30rU Q (F y)) t
    let Row (B : Cov2) (u : SpaceTimeModel→ℝ) :=
      (∑ i : Ix3, fderiv ℝ (fun y=>chartB B (c30rHeightPoint w y)
        (E (horizontalCyclicFirst i) (c30rHeightPoint w y))
        (E (horizontalCyclicSecond i) (c30rHeightPoint w y))) b (horizontalSpatialAxis i))
      = ∑ i : Ix3,Ω (horizontalCyclicFirst i) (horizontalCyclicSecond i)* fderiv ℝ u z (E i z)
    let Z₁ := W.c30rFirst Q l t
    let Z₂ := W.c30rSecond Q l t
    Row (actualCoordinatePull F (readRealTwo Z₁)) (fun y=>(p₁ y).re) ∧
    Row (actualCoordinatePull F (readImagTwo Z₁)) (fun y=>(p₁ y).im) ∧
    Row (actualCoordinatePull F (readRealTwo Z₂)) (fun y=>(p₂ y).re) ∧
    Row (actualCoordinatePull F (readImagTwo Z₂)) (fun y=>(p₂ y).im) := by
  intro z t v E Ω p₁ p₂ Row Z₁ Z₂
  let a := Real.sqrt (1-s^2)
  let Y := a • eAxis 0
  let T := eAxis 0
  let I := c30rHeightPoint w
  let x := F z
  let C := c30rTrueLiftVerticalCoefficient D Q p s v w
  let U := W.c30rU Q
  let χ := fun y=>chiAngle (U y) t
  let d := registeredAngleD U t
  have hx : x∈W.dom := phys.self_of_nhds.1
  have sc : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  have h2 : ContDiffAt ℝ 2 F z := fs.of_le (by norm_num)
  have dF := h2.differentiableAt (by norm_num)
  have d0 := c30rPhysicalDenominator_interval_floor Q s sc.1 sc.2 _
    (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q _ hf)
  have δ : 0 < actualPhysicalD H Q.a Q.b Q.ψ s (c30rSourceRoom D p z) :=
    (sq_pos_of_pos d0.1).trans_le d0.2.2.1
  have dEq : d x=actualPhysicalD H Q.a Q.b Q.ψ s (c30rSourceRoom D p z) :=
    (c30rRegisteredDOnPhysicalFiber W Q x hx s sc).trans
      (congrArg (actualPhysicalD H Q.a Q.b Q.ψ s) phys.self_of_nhds.2)
  have nχ : χ x≠0 := by
    intro zero
    rw [←dEq] at δ
    change 0 < Complex.normSq (χ x) at δ
    rw [zero,map_zero] at δ
    exact lt_irrefl _ δ
  have χread : χ x=registeredChiParameter U x s := by
    change denominator (U x) ((Real.cos t:ℝ):ℂ)=_
    rw [show Real.cos t=s from Real.cos_arccos (by linarith only [sc.1]) sc.2]
    rfl
  have room := W.produces_originalRotationChart Q.o orient Q.a Q.b Q.ψ
    Q.aDeriv Q.bDeriv Q.twistDeriv Q.aFlow Q.bFlow Q.twistFlow
  have normW (y : SpaceTimeModel) (hy : y∈W.dom) : l y 0=1-(registeredAngleDenPoly U).eval y s := by
    rw [actual_registered_den_poly_eval,W.c30rPhysicalChi_read Q s y hy]
    exact good.2.1 y hy
  obtain ⟨_,_,_,T₁,T₂,reg⟩ := actual_classification_c30r_local_action W.dom W.metric
    (W.originalErnst Q.a Q.b Q.ψ) (W.originalPhi Q.a Q.b) W.originalMaxwell
    (W.originalCorrected Q.a Q.b) room
    (W.originalPhi_stationary Q.a Q.b Q.aFlow Q.bFlow) W.originalMaxwell_stationary
    s sc.1 sc.2 l good.1 normW good.2.2
  have fld := (reg x hx (fun n=>nχ (χread.trans n))).2
  obtain ⟨_,_,measure⟩ := c30rTod5_the_same_original_written_ernst_scalars_pay_their_four_true_native_clock_contractions
    W Q s sc l orient F z dF (c30rTimeAffineClockColumn F time z dF) hx nχ fld
  obtain ⟨r₁,i₁,r₂,i₂⟩ := c30rTod5_the_same_registered_electrovac_room_gives_all_four_real_closed_native_books
    W Q s sc l orient good st F z h2 hx nχ
  obtain ⟨_,vd,vt⟩ := c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s z W l good st F fs time phys
  have sp : c30rSpatialProjection z=b := c30rHeightPoint_spatial w b
  have dd : DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z) :=
    sp.symm ▸ (wd.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have cD (i : Ix3) := c30rTrueVerticalCoefficientJets D Q p s sc w z hz hf dd v vd vt i
  have dI : DifferentiableAt ℝ I b :=
    (actualAxisRepack.symm.contDiff.contDiffAt.comp b (wd.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have ev (i : Ix3) : E i=fun y=>eAxis i.succ+C i y • T :=
    funext (fun y=>c30rHorizontalBasisHasTheTrueVerticalCoefficient D Q p s v w y i)
  have ed (i : Ix3) : DifferentiableAt ℝ (E i) z := by
    rw [ev]
    exact (differentiableAt_const _).add ((cD i).1.smul (differentiableAt_const T))
  have eT (i : Ix3) : fderiv ℝ (E i) z T=0 := by
    rw [ev,(((cD i).1.hasFDerivAt.smul_const T).const_add (eAxis i.succ)).fderiv]
    change (fderiv ℝ (C i) z T) • T=0
    rw [(cD i).2,zero_smul]
  have leg (i : Ix3) : ∃ c : ℝ,E i z=fderiv ℝ I b (horizontalSpatialAxis i)+c • T := by
    have axis : horizontalSpatialAxis i=endUnitAxis i := by
      ext j
      simp [horizontalSpatialAxis,endUnitAxis,Pi.single_apply,eq_comm]
    rw [ev,axis]
    change ∃ c : ℝ, eAxis i.succ+C i z • T=fderiv ℝ (c30rHeightPoint w) b (endUnitAxis i)+c • T
    rw [c30rTrueTangentColumnOfHeight w b (wd.differentiableAt (by norm_num))]
    refine ⟨C i z-c30rHeightSlope w z i,?_⟩
    change eAxis i.succ+C i z • T=(eAxis i.succ+c30rHeightSlope w z i • T)+
      (C i z-c30rHeightSlope w z i) • T
    rw [add_assoc,←add_smul]
    congr 2
    ring
  have br (i j : Ix3) : chartTrueFieldBracket (E i) (E j) z=Ω i j • Y :=
    c30rActualElectrovacBracketIsOriginalThetaCurvature D Q p s hs w b wd hz hf
      W l F orient good st fs time phys i j
  have endBook (B : Cov2) (φ : SpaceTimeModel→ℝ)
      (bc : C30RTod5TrueClosedChartTwoAt (actualCoordinatePull F B) z)
      (bs : ∀ i j,translationInvariantOn T (fun y=>B y i j) W.dom)
      (read : ∀ i,fderiv ℝ φ z (E i z)=chartB (actualCoordinatePull F B) z Y (E i z)) :
      Row (actualCoordinatePull F B) φ := by
    let Φ := actualCoordinatePull F B
    have fixed := c30rTod5_the_actual_time_affine_pullback_of_the_same_two_form_retains_its_stationary_clock_germ
      B F z W.dom h2 time (phys.mono (fun _ e=>e.1)) bs
    have vfix : ∀ᶠ r : ℝ in 𝓝 0,chartB Φ (normChartLine z T r)=chartB Φ z :=
      fixed.mono (fun r e=>by
        have e' : Φ (normChartLine z T r)=Φ z := e
        exact congrArg (fun C : Matrix Ix4 Ix4 ℝ=>chartB (fun _=>C) 0) e')
    have DT : fderiv ℝ (chartB Φ) z T=0 :=
      (norm_chart_line_differentiates (chartB Φ) T bc.regular).unique
        ((hasDerivAt_const (0:ℝ) (chartB Φ z)).congr_of_eventuallyEq vfix)
    have law := c30rTod5_the_closed_native_Maxwell_form_pays_the_actual_graph_cyclic_flux
      Φ I b T Y E Ω dI bc DT ed eT leg br
    change (∑ i : Ix3, fderiv ℝ (fun y=>chartB Φ (I y)
      (E (horizontalCyclicFirst i) (I y)) (E (horizontalCyclicSecond i) (I y)))
        b (horizontalSpatialAxis i))=
      ∑ i : Ix3,Ω (horizontalCyclicFirst i) (horizontalCyclicSecond i)*fderiv ℝ φ z (E i z)
    calc
      _ = ∑ i : Ix3, Ω (horizontalCyclicFirst i) (horizontalCyclicSecond i)*
          chartB Φ z Y (E i z) := law
      _ = _ := Finset.sum_congr rfl (fun i _=>congrArg
        (fun v : ℝ=>Ω (horizontalCyclicFirst i) (horizontalCyclicSecond i)*v) (read i).symm)
  have realStat (Z : SpaceTimeModel→Two)
      (Tz : ∀ i j,translationInvariantOn T (fun y=>Z y i j) W.dom) (i j : Ix4) :
      translationInvariantOn T (fun y=>readRealTwo Z y i j) W.dom :=
    fun r y hy h' => congrArg Complex.re (Tz i j r y hy h')
  have imagStat (Z : SpaceTimeModel→Two)
      (Tz : ∀ i j,translationInvariantOn T (fun y=>Z y i j) W.dom) (i j : Ix4) :
      translationInvariantOn T (fun y=>readImagTwo Z y i j) W.dom :=
    fun r y hy h' => congrArg Complex.im (Tz i j r y hy h')
  exact ⟨endBook _ _ r₁ (realStat Z₁ T₁) (fun i=>(measure (E i z)).1),
    endBook _ _ i₁ (imagStat Z₁ T₁) (fun i=>(measure (E i z)).2.1),
    endBook _ _ r₂ (realStat Z₂ T₂) (fun i=>(measure (E i z)).2.2.1),
    endBook _ _ i₂ (imagStat Z₂ T₂) (fun i=>(measure (E i z)).2.2.2)⟩

#print axioms c30rTod5_the_original_four_Maxwell_potentials_pay_their_same_native_height_cyclic_flux
end
end EMClassification.Tod4
