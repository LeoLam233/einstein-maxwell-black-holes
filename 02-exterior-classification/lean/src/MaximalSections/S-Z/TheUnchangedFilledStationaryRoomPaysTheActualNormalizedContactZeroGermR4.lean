
import C30RTod5TheSameNativeLapseAndMassGiveTheExactScaledGapAndItsTrueComparisonRimPriceR3
import C30RTod5AnActualPositiveAngleMaximalGraphPaysTheLocalContactVanishingWithoutSeparatePhysicalInputsR6
import C30RTod5SharpContactContinuationR2
import C30RLead14RealADMResidualReconstructionR2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C2_REGISTERED_PRESSURE_COVARIANCE_R4
import C30RSeatHorizontalStationaryFlux

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic
open Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

variable {M S B : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace B]
    [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
    {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}

/-- On every genuinely unchanged room of a single filled stationary
solution, the literal native graph solves the original physical
equation pointwise. Its normalized continuation quantity is exactly
positive L² times the physical squared gap on that same graph. On
any smaller true interior subregion where it is nonnegative, an
actual zero forces a zero germ of the very same filled function. -/
theorem c30rTod5_the_same_uncut_filling_graph_register_pays_the_original_normalized_contact_zero_germ
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Q : ActualNormalizedErnstPotentials H)
    (p : C30RBase H) (s : ℝ) (hs : s∈Ico (0:ℝ) 1)
    {A : ActualSpatialMetricAtlas B} (F : C30RTod5ActualSameFillingSharpFamily A)
    (L : ℝ→B→ℝ) (u : B→ℝ) (P : B)
    (sm : ∀ p,ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target)
    (press : (F.nativeSharp s).pressureAdmissible 0 u)
    (max : actualFillingCompactADMPhysicalResidual A (F.nativeSharp s) 0 u=0)
    (O : Set SpaceModel) (op : IsOpen O) (oA : O⊆(A.chart P).target)
    (reads : ∀ v y,y∈O→(F.G s P y)=
      c30rGSharpFromOriginal D Q p s (actualAxisRepack.symm (v,y)))
    (room : ∀ y∈O,
      let w := u∘(A.chart P).symm
      c30rInsideSource H p (c30rHeightPoint w y) ∧
      c30rOriginalF H (c30rLocalGraphInSpacetime D p w y)<1 ∧
      L s ((A.chart P).symm y)=c30rSourceL D Q p s (c30rHeightPoint w y)) :
    let w := u∘(A.chart P).symm
    let g := c30rTod5NativeSharpContactGap F L s u ∘ (A.chart P).symm
    let m := c30rTod5MeasuredContactMass D Q p s w
    let N := c30rOriginalMeasuredGraphLapse D Q p s w
    let G := c30rGSharpFromOriginal D Q p s
    (∀ y∈O,0<stationaryGraphPressure G (c30rHeightSlope w) (c30rHeightPoint w y) ∧
      c30rTrueSharpGraphEquation G w y ∧
      g y=(c30rSourceL D Q p s (c30rHeightPoint w y))^2*(m y^2-N y^2)) ∧
    ∀ (U : Set SpaceModel),IsOpen U→U⊆O→(∀ y∈U,0≤g y)→
      ∀ y∈U,g y=0→g=ᶠ[𝓝 y](fun _=>0) := by
  intro w g m N G
  let gFill := (F.nativeSharp s).metricAt 0 P
  let read := actualFillingNativeADMRead P
  let J := actualGraphFullJetDisplay w
  have sc : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le⟩
  have sm₂ (p : B) : ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target :=
    (sm p).of_le (by norm_num)
  let C := (F.nativeSharp s).registerSameHeight 0 u sm₂ press
  have metric (y : SpaceModel) (hy : y∈O) : gFill (read y)=G (c30rHeightPoint w y) := by
    change (F.nativeSharp s).metricAt 0 P (actualFillingNativeADMRead P y)=_
    rw [F.nativeSharpReadsAllOriginalMetricSlots]
    exact reads (w y) y hy
  have sp (y : SpaceModel) :
      (actualAxisRepack (read y)).2=y := by simp only [read,actualFillingNativeADMRead,
        ContinuousLinearEquiv.apply_symm_apply]
  have slope (y : SpaceModel) :
      actualFillingNativeGraphSlope A u P (read y)=c30rHeightSlope w (c30rHeightPoint w y) := by
    funext i
    change fderiv ℝ w (actualAxisRepack (read y)).2 (endUnitAxis i)=
      fderiv ℝ w (actualAxisRepack (c30rHeightPoint w y)).2 (endUnitAxis i)
    rw [sp,c30rHeightPoint_spatial]
  have exactP (y : SpaceModel) (hy : y∈O) :
      C.writtenPressure P y=stationaryGraphPressure G (c30rHeightSlope w) (c30rHeightPoint w y) := by
    change stationaryGraphPressure gFill (actualFillingNativeGraphSlope A u P) (read y)=_
    unfold stationaryGraphPressure
    rw [metric y hy,slope]
  have pos (y : SpaceModel) (hy : y∈O) :
      0<stationaryGraphPressure G (c30rHeightSlope w) (c30rHeightPoint w y) := by
    rw [←exactP y hy]
    exact press P y (oA hy)
  have centered (y : SpaceModel) (hy : y∈O) :
      let b := (A.chart P).symm y
      actualFillingCenteredNativePressure A (F.nativeSharp s) 0 b (u∘(A.chart b).symm)=
        stationaryGraphPressure G (c30rHeightSlope w) (c30rHeightPoint w y) := by
    intro b
    have hb : b∈(A.chart P).source := (A.chart P).symm.map_source (oA hy)
    have eq : A.chart P b=y := (A.chart P).right_inv (oA hy)
    change C.writtenPressure b (A.chart b b)=_
    rw [C.writtenPressure_same_physical_point b P b ⟨A.memSource b,hb⟩,eq,exactP y hy]
  have flux (i : Ix3) (y : SpaceModel) (hy : y∈O) :
      (actualGraphVerticalFrozenJetFlux gFill i.succ∘J) y=c30rPulledSpatialFlux G w i y := by
    have sl : actualGraphVerticalPhysicalSlope w=c30rHeightSlope w := by
      funext z a
      exact actualGraph_same_regraph_actual_slope_in_Appendix_axis w (actualAxisRepack z).2 a
    have eq : gFill (c30rHeightPoint w y)=gFill (read y) := by
      unfold c30rHeightPoint gFill ActualFillingNativeADMAtlas.metricAt read actualFillingNativeADMRead
      simp only [ContinuousLinearEquiv.apply_symm_apply]
    change actualGraphVerticalFrozenJetFlux gFill i.succ (actualGraphFullJetDisplay w y)=_
    have fr := (actualGraph_frozen_jet_flux_same_true_regraph_slope gFill w i.succ y (w y)).symm
    change actualGraphVerticalFrozenJetFlux gFill i.succ (actualGraphFullJetDisplay w y)=
      actualGraphVerticalPhysicalFlux gFill (actualGraphVerticalPhysicalSlope w) i.succ (w y,y) at fr
    rw [fr,sl]
    change stationaryGraphSpatialFlux gFill (c30rHeightSlope w) (c30rHeightPoint w y) i=
      stationaryGraphSpatialFlux G (c30rHeightSlope w) (c30rHeightPoint w y) i
    simp only [stationaryGraphSpatialFlux,chartVolumeDensity,stationaryGraphNormalCoord,
      stationaryGraphPressure,eq,metric y hy]
  have equation (y : SpaceModel) (hy : y∈O) : c30rTrueSharpGraphEquation G w y := by
    let b := (A.chart P).symm y
    have hb : b∈(A.chart P).source := (A.chart P).symm.map_source (oA hy)
    have eq : A.chart P b=y := (A.chart P).right_inv (oA hy)
    have raw := c30rLead14_stationary_full_jet_divergence_reads_the_same_compact_ADM_residual
      A (F.nativeSharp s) 0 u sm₂ press P b hb
    have fZ : actualFillingCompactADMPhysicalResidual A (F.nativeSharp s) 0 u b=0 :=
      congrFun max b
    have zD : (∑ i : Ix3,fderiv ℝ (actualGraphVerticalFrozenJetFlux gFill i.succ∘J) y (endUnitAxis i))=0 := by
      change actualFillingCompactADMPhysicalResidual A (F.nativeSharp s) 0 u b=
        (∑ i : Ix3,fderiv ℝ (actualGraphVerticalFrozenJetFlux gFill i.succ∘J)
          (A.chart P b) (endUnitAxis i))/actualHorizontalChartDensity (A.metric P) (A.chart P b) at raw
      rw [eq,fZ] at raw
      have d : 0<actualHorizontalChartDensity (A.metric P) y :=
        Real.sqrt_pos.mpr (A.metricPositive P y (oA hy))
      have p := (eq_div_iff d.ne').mp raw
      exact p.symm.trans (zero_mul _)
    have div : (∑ i : Ix3,fderiv ℝ (c30rPulledSpatialFlux G w i) y (endUnitAxis i))=0 := by
      have read (i : Ix3) :
          fderiv ℝ (actualGraphVerticalFrozenJetFlux gFill i.succ∘J) y=
            fderiv ℝ (c30rPulledSpatialFlux G w i) y := by
        have E : (actualGraphVerticalFrozenJetFlux gFill i.succ∘J)=ᶠ[𝓝 y] c30rPulledSpatialFlux G w i :=
          (op.eventually_mem hy).mono (fun z hz=>flux i z hz)
        exact E.fderiv_eq
      simpa only [read] using zD
    have hs₂ : ContDiffAt ℝ 2 w y := (sm₂ P y (oA hy)).contDiffAt ((A.chart P).open_target.mem_nhds (oA hy))
    have hv := (room y hy)
    have e := c30rTrueFourDivergenceIsOwnGraphFlux D Q p s sc w y (hs₂.differentiableAt (by norm_num))
      ((hs₂.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)) hv.1 hv.2.1 (pos y hy)
    unfold c30rTrueSharpGraphEquation
    rw [e.2,div,zero_div]
  have scale (y : SpaceModel) (hy : y∈O) :
      g y=(c30rSourceL D Q p s (c30rHeightPoint w y))^2*(m y^2-N y^2) := by
    let ℓ := c30rSourceL D Q p s (c30rHeightPoint w y)
    let P₀ := stationaryGraphPressure G (c30rHeightSlope w) (c30rHeightPoint w y)
    have vad := room y hy
    have positive : 0<ℓ := c30rTrueGlobalLPositive Q s sc _ vad.2.1
    have q := (c30rTod5_the_original_pressure_and_positive_L_give_the_same_weighted_contact_gap_and_base_lapse
      s ℓ P₀ sc positive (pos y hy)).2
    change g y=ℓ^2*(m y^2-N y^2)
    change c30rTod5NativeSharpContactGap F L s u ((A.chart P).symm y)=ℓ^2*(m y^2-N y^2)
    unfold c30rTod5NativeSharpContactGap
    rw [centered y hy,vad.2.2]
    exact q.symm
  refine ⟨fun y hy=>⟨pos y hy,equation y hy,scale y hy⟩,?_⟩
  intro U Uo sub ng y hy yz
  let gap := fun b=>m b^2-N b^2
  have hYo := sub hy
  have wS : ContDiffAt ℝ ∞ w y :=
    (sm P y (oA hYo)).contDiffAt ((A.chart P).open_target.mem_nhds (oA hYo))
  have wNear : ∀ᶠ b in 𝓝 y,ContDiffAt ℝ ∞ w b := by
    filter_upwards [(A.chart P).open_target.mem_nhds (oA hYo)] with b hb
    exact (sm P b hb).contDiffAt ((A.chart P).open_target.mem_nhds hb)
  have eg : ∀ᶠ b in 𝓝 y,c30rTrueSharpGraphEquation G w b :=
    (op.eventually_mem hYo).mono equation
  have nz : ∀ᶠ b in 𝓝 y,0≤gap b := by
    filter_upwards [Uo.mem_nhds hy] with b hb
    have e := ng b hb
    rw [scale b (sub hb)] at e
    have Left : 0<(c30rSourceL D Q p s (c30rHeightPoint w b))^2 :=
      sq_pos_of_pos (c30rTrueGlobalLPositive Q s sc _ (room b (sub hb)).2.1)
    by_cases known : 0≤gap b
    · exact known
    · exact (not_lt_of_ge e (mul_neg_of_pos_of_neg Left (lt_of_not_ge known))).elim
  have mz : gap y=0 := by
    rw [scale y hYo] at yz
    exact (mul_eq_zero.mp yz).resolve_left
      (pow_ne_zero _ (c30rTrueGlobalLPositive Q s sc _ (room y hYo).2.1).ne')
  have core := c30rTod5_a_zero_of_the_nonnegative_true_contact_gap_on_the_same_positive_angle_maximal_graph_is_open
    D Q p s hs w y wS wNear (room y hYo).1 (room y hYo).2.1 (pos y hYo) eg nz mz
  filter_upwards [core,op.mem_nhds hYo] with b eq hb
  rw [scale b hb,show m b^2-N b^2=0 from eq,mul_zero]

#print axioms c30rTod5_the_same_uncut_filling_graph_register_pays_the_original_normalized_contact_zero_germ
end
end EMClassification.Tod4
