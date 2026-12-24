
import C30RTod5TheSameNativeShiftedPrimitiveMeasuresTheClockAndTheActualGraphHeightDifferentialR4
import C30RSeatHorizontalElectrovacBracket
import C30RSeatHorizontalNativeSmoothRank

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Matrix BigOperators Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- The graph height is not set equal to zero. Its exact differential
appears in the two original shifted-primitive evaluations and cancels
by the true symmetric Hessian of that same height. The remaining
bracket is the real horizontal bracket on the registered primitive. -/
theorem c30rTod5_the_unflattened_original_graph_has_its_own_shifted_primitive_curvature
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1)
    (w : SpaceModel→ℝ) (b : SpaceModel) (wd : ContDiffAt ℝ ∞ w b)
    (hz : c30rInsideSource H p (c30rHeightPoint w b))
    (hf : c30rOriginalF H (c30rLocalGraphInSpacetime D p w b)<1)
    (hp : 0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s)
      (c30rHeightSlope w) (c30rHeightPoint w b))
    {q : H.outside} (W : ActualAffinePhysicalBox H q) (l : SpaceTimeModel→V4)
    (F : SpaceTimeModel→SpaceTimeModel) (orient : W.c30rPositive Q) (good : W.c30rPrimitive Q s l)
    (st : ∀ i, translationInvariantOn (eAxis 0) (fun y=>l y i) W.dom)
    (fs : ContDiffAt ℝ ∞ F (c30rHeightPoint w b))
    (time : ∀ (y : SpaceTimeModel) (t : ℝ), F (y+t • eAxis 0)=F y+t • eAxis 0)
    (phys : ∀ᶠ y in 𝓝 (c30rHeightPoint w b),
      F y∈W.dom ∧ c30rOriginalBoxRead W (F y)=c30rSourceRoom D p y) :
    let z := c30rHeightPoint w b
    let v := c30rReadOne F l
    let B := fun y=>c30rGaugeOne (v y)
    let A := c30rSourceRankField D Q p s v
    let a := Real.sqrt (1-s^2)
    let ell := c30rSourceLambda s
    let Yflat := fun y=>chartB A y (a • eAxis 0)
    let δ := c30rOriginalActiveD D Q p s
    let β := horizontalShiftedPrimitive a ell δ Yflat B (axisRead 0)
    let m := (1+s)^2/(2*c30rSourceL D Q p s z)
    let E := fun i y=>c30rNativeHorizontalGraphColumn D Q p s v w y i
    (DifferentiableAt ℝ B z ∧ DifferentiableAt ℝ Yflat z ∧
      sectionExteriorAt B z (eAxis 0)=fderiv ℝ δ z) ∧
    ∀ i j, sectionExteriorAt β z (E i z) (E j z)=
      -m*c30rTrueHorizontalCurvature D Q p s w b i j := by
  intro z v B A a ell Yflat δ β m E
  let T := eAxis 0
  let g := c30rSourceMetric D p
  let L := c30rSourceL D Q p s
  let projS := c30rSpatialProjection
  let dτ := axisRead 0
  let C := c30rTrueLiftVerticalCoefficient D Q p s v w
  have sc : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  have h2 : ContDiffAt ℝ 2 w b := wd.of_le (by norm_num)
  have sp : projS z=b := c30rHeightPoint_spatial w b
  have dd : DifferentiableAt ℝ (fderiv ℝ w) (projS z) :=
    sp.symm ▸ (h2.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have d0 := c30rPhysicalDenominator_interval_floor Q s sc.1 sc.2 _
    (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q _ hf)
  have δ0 : δ z≠0 := ((sq_pos_of_pos d0.1).trans_le d0.2.2.1).ne'
  have L0 : L z≠0 := (c30rTrueGlobalLPositive Q s sc _ hf).ne'
  have hs1 : 1+s≠0 := by linarith only [hs.1]
  have ell0 : ell≠0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hs.2.ne)) hs1
  have a2 : a^2=1-s^2 := Real.sq_sqrt (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2.le) (show 0≤1+s by linarith only [hs.1])])
  obtain ⟨norm,vd,vt⟩ := c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s z W l good st F fs time phys
  obtain ⟨_,dδ,dL⟩ := c30rGenuineSharpMetricAndPricesSmooth D Q p s sc z hz hf
  have ρd : DifferentiableAt ℝ δ z := dδ.differentiableAt (by simp)
  have Bd : DifferentiableAt ℝ B z := by
    unfold B c30rGaugeOne
    exact DifferentiableAt.fun_sum (fun i _=>(vd i).smul (differentiableAt_const _))
  have Areg : ContDiffAt ℝ ∞ A z :=
    (c30rTrueSmoothRankAndNormal D Q p s sc w z (sp.symm ▸ wd) hz hf hp v
      (c30rGraphGaugeIsSmoothInTheSameRegister W Q s l good F z fs phys.self_of_nhds.1)).1
  have Gslot (k : Ix4) :
      DifferentiableAt ℝ (fun y=>A y 0 k) z :=
    (contDiffAt_pi.mp (contDiffAt_pi.mp Areg 0) k).differentiableAt (by simp)
  have Yeq : Yflat = fun y=>a • c30rGaugeOne (fun k=>A y 0 k) := by
    funext y
    apply ContinuousLinearMap.ext
    intro U
    change chartB A y (a • T) U = (a • c30rGaugeOne (fun k=>A y 0 k)) U
    rw [←sum_smul_eAxis U]
    simp only [map_smul,ContinuousLinearMap.smul_apply,map_sum,T,chartB_axes,c30rGaugeOne_axis]
  have Yd : DifferentiableAt ℝ Yflat z := by
    rw [Yeq]
    have h : DifferentiableAt ℝ (fun y : SpaceTimeModel=>c30rGaugeOne (fun k=>A y 0 k)) z := by
      unfold c30rGaugeOne
      exact DifferentiableAt.fun_sum (fun k _=>(Gslot k).smul (differentiableAt_const _))
    exact h.const_smul a
  have dβ : DifferentiableAt ℝ β z := by
    have H := ((ρd.inv δ0).smul Bd).add_const dτ
    exact (Yd.const_smul (1/2:ℝ)).add (H.const_smul (a/(2*ell)))
  have bLine : ∀ᶠ t : ℝ in 𝓝 0, B (normChartLine z T t)=B z := vt.mono (fun _ h=>congrArg c30rGaugeOne h)
  have bT : fderiv ℝ B z T=0 :=
    (norm_chart_line_differentiates B T Bd).unique ((hasDerivAt_const (0:ℝ) (B z)).congr_of_eventuallyEq bLine)
  have nB : (fun y=>B y T) =ᶠ[𝓝 z] fun y=>1-δ y :=
    norm.mono (fun y eq=>(c30rGaugeOne_axis (v y) 0).trans eq)
  have dB : fderiv ℝ (fun y=>B y T) z = -fderiv ℝ δ z := by
    rw [nB.fderiv_eq]
    change fderiv ℝ ((fun _ : SpaceTimeModel=>(1:ℝ))-δ) z=_
    simpa only [zero_sub] using ((hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) z).sub ρd.hasFDerivAt).fderiv
  have bslot : sectionExteriorAt B z T=fderiv ℝ δ z := by
    apply ContinuousLinearMap.ext
    intro U
    have v' := congrArg (fun L : SpaceTimeModel→L[ℝ]ℝ=>L U)
      (Bd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℝ) T z)).fderiv
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply,map_zero,add_zero] at v'
    rw [dB,ContinuousLinearMap.neg_apply] at v'
    change fderiv ℝ B z T U-fderiv ℝ B z U T=fderiv ℝ δ z U
    rw [bT,ContinuousLinearMap.zero_apply]
    change -(fderiv ℝ δ z) U=0+(fderiv ℝ B z U) T at v'
    linarith only [v']
  refine ⟨⟨Bd,Yd,bslot⟩,?_⟩
  have pricing (y : SpaceTimeModel) (hy : c30rInsideSource H p y) (l0 : L y≠0) :
      L y*(1+ell*chartB g y T T)=δ y := by
    have read : chartB g y T T=H.g (c30rSourceRoom D p y)
        (H.T (c30rSourceRoom D p y)) (H.T (c30rSourceRoom D p y)) := by
      rw [chartB_axes]
      change H.g _ (mfderiv STModel STModel (c30rSourceRoom D p) y T)
        (mfderiv STModel STModel (c30rSourceRoom D p) y T)=_
      rw [c30rSourceClockIsOriginal D p y hy]
    let b₀ := 1+ell*chartB g y T T
    have e : L y=δ y/b₀ := by
      change δ y/(1-ell*(-H.g (c30rSourceRoom D p y)
        (H.T (c30rSourceRoom D p y)) (H.T (c30rSourceRoom D p y))))=_
      unfold b₀
      rw [read, mul_neg,sub_neg_eq_add]
    have b0 : b₀≠0 := by intro h; apply l0; rw [e,h,div_zero]
    change L y*b₀=δ y
    exact (congrArg (fun x : ℝ=>x*b₀) e).trans (div_mul_cancel₀ _ b0)
  have gRead : ∀ᶠ y in 𝓝 z,
      β y (a • T)=(1+s)^2/(2*L y) ∧
      ∀ i : Ix3, β y (E i y)=(a/(2*ell))*fderiv ℝ w (projS y) (endUnitAxis i) := by
    filter_upwards [(c30rInsideSourceOpen H p).mem_nhds hz,norm,
      dδ.continuousAt.eventually_ne δ0,dL.continuousAt.eventually_ne L0] with y hy ny yd yl
    have r := c30rTod5_actual_native_shifted_primitive_reads_the_clock_and_the_original_unflattened_graph_leg
      g A y (v y) (δ y) (L y) ell a s rfl yd yl ell0 hs1 ny (pricing y hy yl) a2 rfl
    refine ⟨r.1,fun i=>?_⟩
    have γ : dτ (c30rGraphTangentColumn (c30rHeightSlope w y) i) =
        fderiv ℝ w (projS y) (endUnitAxis i) := by
      change (eAxis i.succ+c30rHeightSlope w y i • T) 0=_
      have e : eAxis i.succ 0=0 := by
        change (if (0:Ix4)=i.succ then (1:ℝ) else 0)=0
        exact if_neg (Ne.symm i.succ_ne_zero)
      change eAxis i.succ 0+c30rHeightSlope w y i*T 0=_
      rw [e,show T 0=1 by rfl,zero_add,mul_one]
      rfl
    have q := r.2 (c30rGraphTangentColumn (c30rHeightSlope w y) i)
    exact q.trans (congrArg (fun a' : ℝ=>(a/(2*ell))*a') γ)
  have dr (k : Ix3) :=
    (c30rTrueVerticalCoefficientJets D Q p s sc w z hz hf dd v vd vt k).1
  have eD (k : Ix3) : DifferentiableAt ℝ (E k) z := by
    have e : E k=fun y=>eAxis k.succ+C k y • T :=
      funext (fun y=>c30rHorizontalBasisHasTheTrueVerticalCoefficient D Q p s v w y k)
    rw [e]
    exact (differentiableAt_const _).add ((dr k).smul (differentiableAt_const T))
  have axes (i : Ix3) : projS (E i z)=endUnitAxis i := by
    have ei : E i z=eAxis i.succ+C i z • T :=
      c30rHorizontalBasisHasTheTrueVerticalCoefficient D Q p s v w z i
    have projTime : projS T=0 := by
      change (actualAxisRepack (eAxis 0)).2=0
      rw [actual_axisRepack_axis0]
    have projAngle : projS (eAxis i.succ)=endUnitAxis i := by
      ext j
      change (eAxis i.succ) j.succ=endUnitAxis i j
      simp [eAxis,endUnitAxis,eq_comm]
    rw [ei,map_add,map_smul,projTime,projAngle,smul_zero,add_zero]
  have hl (i j : Ix3) :
      fderiv ℝ (fun y=>β y (E j y)) z (E i z) =
        (a/(2*ell))*fderiv ℝ (fderiv ℝ w) b (endUnitAxis i) (endUnitAxis j) := by
    let R : SpaceTimeModel→ℝ := fun y=>(a/(2*ell))*fderiv ℝ w (projS y) (endUnitAxis j)
    have germ : (fun y=>β y (E j y)) =ᶠ[𝓝 z] R := gRead.mono (fun _ e=>e.2 j)
    let Lⱼ : (SpaceModel→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ (endUnitAxis j)
    have ex : HasFDerivAt R _ z :=
      (Lⱼ.hasFDerivAt.comp z (dd.hasFDerivAt.comp z projS.hasFDerivAt)).const_mul (a/(2*ell))
    rw [germ.fderiv_eq,ex.fderiv]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,axes,sp]
    rfl
  intro i j
  have sym := h2.isSymmSndFDerivAt (by norm_num) (endUnitAxis i) (endUnitAxis j)
  have br := c30rActualElectrovacBracketIsOriginalThetaCurvature D Q p s hs w b h2 hz hf
    W l F orient good st fs time phys i j
  have hel := actualOneForm_derivative_on_moving_fields β (E i) (E j) z dβ (eD i) (eD j)
  change sectionExteriorAt β z (E i z) (E j z)=
    fderiv ℝ (fun y=>β y (E j y)) z (E i z)-fderiv ℝ (fun y=>β y (E i y)) z (E j z)-
      β z (chartTrueFieldBracket (E i) (E j) z) at hel
  rw [hel,hl i j,hl j i,sym,sub_self,zero_sub,br,map_smul,smul_eq_mul,gRead.self_of_nhds.1]
  ring

#print axioms c30rTod5_the_unflattened_original_graph_has_its_own_shifted_primitive_curvature
end
end EMClassification.Tod4
