
import C30RTod5TheSameOriginalHeightPaysItsFullShiftedPrimitiveCurvatureWithoutFlatteningTheGraphR7
import C30RTod5TheTrueNativeRankOfTheSameHeightReadsItsOneShiftedKillingEquationWithItsPhysicalOrientationR4
import TOD4_HORIZONTAL_ACTUAL_SAME_FIELD_RE_S_CURVATURE_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Matrix BigOperators Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

private theorem c30rTod5PointPair_add
    (P Q : R4) (z U V : SpaceTimeModel) :
    chartB (fun _=>P+Q) z U V =
      chartB (fun _=>P) z U V+chartB (fun _=>Q) z U V := by
  simp only [chartB_eval,Matrix.add_apply,add_mul,Finset.sum_add_distrib]

private theorem c30rTod5PointPair_smul
    (P : R4) (c : ℝ) (z U V : SpaceTimeModel) :
    chartB (fun _=>c • P) z U V=c*chartB (fun _=>P) z U V := by
  simp only [chartB_eval,Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

private theorem c30rTod5RankCongruenceReadsTheActualPrimitiveExterior
    (v : SpaceTimeModel→V4) (δ : ℝ) (z U V : SpaceTimeModel)
    (dB : DifferentiableAt ℝ (fun y=>c30rGaugeOne (v y)) z) :
    let B := fun y=>c30rGaugeOne (v y)
    let R := actualRankA stationTime (v z) δ
    chartB (fun _=>R.transpose*writtenZetaExterior v z*R) z U V =
      sectionExteriorAt B z
        (U+(B z U/δ) • eAxis 0) (V+(B z V/δ) • eAxis 0) := by
  intro B R
  let P := c30rCoordinateRankLift (v z) δ
  have t (u : SpaceTimeModel) : P u=u+(B z u/δ) • eAxis 0 := by
    change u+(δ⁻¹*B z u) • eAxis 0=_
    rw [div_eq_mul_inv,mul_comm]
  have mat : fluxTransferMatrix P=R := by
    ext i j
    rw [fluxTransferMatrix_apply,t,c30rGaugeOne_axis]
    simp only [R,actualRankA,Matrix.add_apply,rankTerm_slot,Matrix.one_apply,stationTime]
    change (if i=j then 1 else 0)+(v z j/δ)*(if i=0 then 1 else 0)=_
    by_cases h : i=0 <;> simp [h]
  have slots (i j : Ix4) :
      chartB (fun _=>R.transpose*writtenZetaExterior v z*R) z (eAxis i) (eAxis j)=
        chartB (writtenZetaExterior v) z (P (eAxis i)) (P (eAxis j)) := by
    rw [chartB_axes,←mat]
    exact fluxTransferMatrix_pair (writtenZetaExterior v) z P i j
  have eq : chartB (fun _=>R.transpose*writtenZetaExterior v z*R) z U V =
      chartB (writtenZetaExterior v) z (P U) (P V) := by
    rw [←sum_smul_eAxis U,←sum_smul_eAxis V]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,slots]
  have same : (fun y i=>B y (eAxis i))=v := by
    funext y i
    exact c30rGaugeOne_axis _ _
  rw [eq,←same,actual_exterior_covector_chartB B z dB,t U,t V]

/-- Exact equation (mc) before orthonormalizing: the real two-field
combination on the original lifted tangents is minus m times the
actual primitive-independent curvature of that graph. No Killing
differential, harmonic potential, or horizontal twist is inserted
as extra physical input. -/
theorem c30rTod5_the_original_positive_parameter_maxwell_combination_is_the_same_horizontal_curvature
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
    (jac : IsUnit (actualChartJacobian F (c30rHeightPoint w b)).det)
    (time : ∀ (y : SpaceTimeModel) (t : ℝ), F (y+t • eAxis 0)=F y+t • eAxis 0)
    (phys : ∀ᶠ y in 𝓝 (c30rHeightPoint w b),
      F y∈W.dom ∧ c30rOriginalBoxRead W (F y)=c30rSourceRoom D p y) :
    let z := c30rHeightPoint w b
    let t := Real.arccos s
    let v := c30rReadOne F l
    let A := c30rSourceRankField D Q p s v
    let E := c30rNativeHorizontalGraphColumn D Q p s v w z
    let R₁ := actualCoordinatePull F (readRealTwo (W.c30rFirst Q l t))
    let R₂ := actualCoordinatePull F (readRealTwo (W.c30rSecond Q l t))
    let ε := c30rOrientationOfFrame (actualChartJacobian F z)
    let q₁ := writtenAngleQFirst (W.c30rU Q (F z)) (W.originalPhi Q.a Q.b (F z)) t
    let S₁ := fun y=>physicalPointDual (A y) (R₁ y) ε
    let m := (1+s)^2/(2*c30rSourceL D Q p s z)
    ∀ i j, chartB R₂ z (E i) (E j)+q₁.re*chartB R₁ z (E i) (E j)+
      q₁.im*chartB S₁ z (E i) (E j)= -m*c30rTrueHorizontalCurvature D Q p s w b i j := by
  intro z t v A E R₁ R₂ ε q₁ S₁ m i j
  let a := Real.sqrt (1-s^2)
  let ell := c30rSourceLambda s
  let T := eAxis 0
  let B := fun y=>c30rGaugeOne (v y)
  let Yflat := fun y=>chartB A y (a • T)
  let Y₀ := fun y=>chartB A y T
  let δ := c30rOriginalActiveD D Q p s
  let U := E i
  let V := E j
  let R := actualRankA stationTime (v z) (δ z)
  let β := horizontalShiftedPrimitive a ell δ Yflat B (axisRead 0)
  have sc : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  have a0 : a≠0 := (Real.sqrt_pos.mpr (by
    nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0<1+s by linarith only [hs.1])])).ne'
  have ell0 : ell≠0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hs.2.ne)) (by linarith only [hs.1])
  have hD := c30rPhysicalDenominator_interval_floor Q s sc.1 sc.2 _
    (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q _ hf)
  have δ0 : δ z≠0 := ((sq_pos_of_pos hD.1).trans_le hD.2.2.1).ne'
  have Jδ : DifferentiableAt ℝ δ z :=
    ((c30rGenuineSharpMetricAndPricesSmooth D Q p s sc z hz hf).2.1).differentiableAt (by simp)
  obtain ⟨⟨Bd,Yd,ΘT⟩,shape⟩ :=
    c30rTod5_the_unflattened_original_graph_has_its_own_shifted_primitive_curvature D Q p s hs w b wd
      hz hf hp W l F orient good st fs time phys
  obtain ⟨_,_,_,_,_,_,same⟩ :=
    c30rTod5_the_same_native_rank_metric_gets_its_original_shifted_killing_equation_at_the_true_parameter
      D Q p s sc z hz hf W l F orient good st fs jac time phys
  have K_y : Yflat = fun y=>a • Y₀ y := by
    funext y
    unfold Yflat Y₀
    exact map_smul (chartB A y) a T
  have invY : Y₀ = fun y=>a⁻¹ • Yflat y := by
    funext y
    rw [K_y,smul_smul,inv_mul_cancel₀ a0,one_smul]
  have dY₀ : DifferentiableAt ℝ Y₀ z := by
    rw [invY]
    exact Yd.const_smul (a⁻¹ : ℝ)
  have yAxis : (fun y k=>Y₀ y (eAxis k))=writtenStationaryY A := by
    funext y k
    change chartB A y T (eAxis k)=A y 0 k
    rw [chartB_axes]
  have Ycurv : sectionExteriorAt Yflat z U V =
      a*chartB (writtenZetaExterior (writtenStationaryY A)) z U V := by
    have HF : HasFDerivAt (fun y : SpaceTimeModel=>a • Y₀ y) (a • fderiv ℝ Y₀ z) z :=
      dY₀.hasFDerivAt.const_smul a
    have dYflat : fderiv ℝ Yflat z=a • fderiv ℝ Y₀ z := by
      rw [K_y]; exact HF.fderiv
    calc
      _ = a*sectionExteriorAt Y₀ z U V := by
        change (fderiv ℝ Yflat z U) V-(fderiv ℝ Yflat z V) U=
          a*((fderiv ℝ Y₀ z U) V-(fderiv ℝ Y₀ z V) U)
        rw [dYflat]
        simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
        ring
      _ = _ := by rw [←yAxis,actual_exterior_covector_chartB Y₀ z dY₀]
  have curlP := c30rTod5RankCongruenceReadsTheActualPrimitiveExterior v (δ z) z U V Bd
  have ext :=
    actualHorizontalShifted_exterior a ell δ Yflat B (axisRead 0) z U V T
      (sectionExteriorAt B z) Jδ Bd Yd δ0 ell0 rfl ΘT
  change sectionExteriorAt β z U V =
      (1/2)*sectionExteriorAt Yflat z U V+
        (a/(2*ell*δ z))*sectionExteriorAt B z
          (U+(B z U/δ z) • T) (V+(B z V/δ z) • T) at ext
  rw [Ycurv,←curlP] at ext
  have e := congrArg (fun P : R4=>chartB (fun _=>P) z U V) (same hs.2)
  simp only [c30rTod5PointPair_add,c30rTod5PointPair_smul] at e
  change chartB R₂ z U V+q₁.re*chartB R₁ z U V+q₁.im*chartB S₁ z U V =
    (a/2)*chartB (writtenZetaExterior (writtenStationaryY A)) z U V+
      (a/(2*ell*δ z))*chartB (fun _=>R.transpose*writtenZetaExterior v z*R) z U V at e
  have target := shape i j
  change sectionExteriorAt β z U V= -m*c30rTrueHorizontalCurvature D Q p s w b i j at target
  rw [e,←target,ext]
  ring

#print axioms c30rTod5_the_original_positive_parameter_maxwell_combination_is_the_same_horizontal_curvature
end
end EMClassification.Tod4
