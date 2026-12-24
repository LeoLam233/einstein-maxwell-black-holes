import C30RSeatSpin.OriginalPhysicalTheSameGenuineFillingContinuesToItsPositiveCutFromItsActualPathsAndMeasuredComparisonBlocksR3
import C30RSeatSpin.OriginalPhysicalTheSameLateRetainedPagesGiveOneOriginalChartAndBothLiteralGraphCoefficientReadingsBeforeCompactnessR2

/-! A true cofinal retained page carries precisely the contact
bound used by the uncut zero-parameter limit, including its real
pressure and the original normalization of its lapse. -/

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

private theorem c30rTod2_dividing_the_actual_positive_graph_pressure_preserves_the_same_nonstrict_contact_cone
    (s L P : ℝ) (S : s∈Icc (0:ℝ) 1) (Lp : 0<L) (Pp : 0<P) :
    (0≤(1+s)^4/4-(1-s^2)*L^((2:ℝ)/3)/P) ↔
    c30rScaledPhysicalLapse s L P≤c30rLocalMassRead s L := by
  have cube : (L^((1:ℝ)/3))^2=L^((2:ℝ)/3) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul Lp.le]
    norm_num
  rw [c30rContactIffRealConePrice s L P S.1 S.2 Lp Pp,cube,sub_nonneg,
    div_le_iff₀ Pp]
  constructor <;> intro h <;> linarith only [h]

/-- The native comparison-core contact gap of the already continued
positive solution is the physical uncut lapse bound on that same
event. Neither a second graph nor a second normalization is used. -/
theorem c30rTod2_the_same_late_filled_contact_cap_is_the_actual_uncut_measured_lapse_to_mass_inequality
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    {B : Type*} [TopologicalSpace B] (A : ActualSpatialMetricAtlas B)
    (F : C30RTod5ActualSameFillingSharpFamily A)
    (L : ℝ→B→ℝ) (s : ℝ) (S : s∈Icc (0:ℝ) 1)
    (b : B) (p : C30RBase H) (u : B→ℝ) (v : C30RBase H→ℝ)
    (hF : c30rOldKillingNormAtBase D p<1)
    (U : Set SpaceModel) (Uo : IsOpen U) (xU : c30rModelCenter H p∈U)
    (xc : A.chart b b=c30rModelCenter H p)
    (height : EqOn (c30rNativeHeight H v p) (u∘(A.chart b).symm) U)
    (metric : ∀ t:ℝ,F.G s b (c30rModelCenter H p)=
      c30rGSharpFromOriginal D Q p s (actualAxisRepack.symm (t,c30rModelCenter H p)))
    (scale : L s b=c30rSourceL D Q p s (c30rBaseOrigin H p))
    (positive : (F.nativeSharp s).pressureAdmissible 0 u) :
    let R := c30rPhysicalReadout D Q s v p
    0<R.2.1 ∧ 0<R.2.2 ∧ R.2.1=L s b ∧
      R.2.2=actualFillingCenteredNativePressure A (F.nativeSharp s) 0 b (u∘(A.chart b).symm) ∧
      (c30rScaledPhysicalLapse s R.2.1 R.2.2≤c30rLocalMassRead s R.2.1 ↔
        0≤c30rTod5NativeSharpContactGap F L s u b) := by
  intro R
  let y := c30rModelCenter H p
  let h := c30rNativeHeight H v p
  let j := u∘(A.chart b).symm
  let G := c30rGSharpFromOriginal D Q p s
  let G' := (F.nativeSharp s).metricAt 0 b
  let P := actualFillingCenteredNativePressure A (F.nativeSharp s) 0 b j
  let z := c30rHeightPoint h y
  let z₀ := actualFillingNativeADMRead b y
  have PP : 0<P := positive b (A.chart b b) ((A.chart b).map_source (A.memSource b))
  have eh : h=ᶠ[𝓝 y]j := (Uo.eventually_mem xU).mono (fun x X=>height X)
  have eG : G' z₀=G z := by
    calc
      G' z₀=F.G s b y := F.nativeSharpReadsAllOriginalMetricSlots s 0 b y
      _=G z := metric (h y)
  have zs : (actualAxisRepack z₀).2=y := by
    simp only [z₀,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have sp : c30rHeightSlope h z=(fun i=>chartDirectional (endUnitAxis i) j (actualAxisRepack z₀).2) := by
    funext i
    change fderiv ℝ h (actualAxisRepack z).2 (endUnitAxis i)=
      fderiv ℝ j (actualAxisRepack z₀).2 (endUnitAxis i)
    rw [c30rHeightPoint_spatial,zs,eh.fderiv_eq]
  have ep : R.2.2=P := by
    change stationaryGraphPressure G (c30rHeightSlope h) z=
      actualFillingCenteredNativePressure A (F.nativeSharp s) 0 b j
    unfold actualFillingCenteredNativePressure
    rw [xc]
    change stationaryGraphPressure G (c30rHeightSlope h) z=
      stationaryGraphPressure G' (fun z i=>chartDirectional (endUnitAxis i) j (actualAxisRepack z).2) z₀
    unfold stationaryGraphPressure
    rw [eG,sp]
  have er : R.2.1=c30rSourceL D Q p s (c30rBaseOrigin H p) :=
    congrArg (fun z : ℝ×ℝ×ℝ=>z.2.1) (c30rFixedBaseClockFreeReadout D Q p s v)
  have lp : 0<c30rSourceL D Q p s (c30rBaseOrigin H p) :=
    c30rTrueGlobalLPositive Q s S _ hF
  have lP : 0<L s b := scale.symm ▸ lp
  have el : R.2.1=L s b := er.trans scale.symm
  refine ⟨er.symm ▸ lp,ep.symm ▸ PP,el,ep,?_⟩
  rw [el,ep]
  exact (c30rTod2_dividing_the_actual_positive_graph_pressure_preserves_the_same_nonstrict_contact_cone s (L s b) P S lP PP).symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_same_late_filled_contact_cap_is_the_actual_uncut_measured_lapse_to_mass_inequality
