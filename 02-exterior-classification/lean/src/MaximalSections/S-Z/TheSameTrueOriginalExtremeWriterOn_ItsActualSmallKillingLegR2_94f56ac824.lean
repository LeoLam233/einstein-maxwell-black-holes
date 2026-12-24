import C30RTod5TheSameActualExtremeFixedAlphaPullbackKeepsTheOriginalCompleteMetricTwoJetOnEveryCompactBufferedComparisonRoomR2
import C30RTod5TheActualFixedAlphaExtremeWriterPreservesOneTrueNegativeDeterminantMarginAndTheEntireActualInverseMatrixBudgetR4
import C30RTod5TheSameActualFixedAlphaSpacetimeWriterKeepsTheOriginalKillingGeneratorWithItsExactSmallClockAndUniformAngularLegs
import C30RTod5TheActualTimelikeScaledExtremeDriftBecomesTheTrueVerticalOnTheSameFixedAlphaWriterWithoutReturningToUnitScaleR2
import C30RTod5TheActualOriginalPhysicalPullAtEveryNonsingularWrittenPointOwnsItsFullLorentzFrameAndSameSymmetry
import C30RTod5TheOriginalFourOrdinaryCoordinateWordsThroughOrderTwoPayTheActualFullScalarFrechetDerivativeOperatorOnTheSamePhysicalRoom

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic Tod3.StationaryTransform
open scoped Topology ContDiff BigOperators Manifold Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S]
 [TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

private theorem tod5_the_physical_stationary_first_axis_is_the_literal_written_time_column (w:E):
    axisRead 0 w=w 0:=by
  let row:E→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix4=>ℝ) 0
  have h(i:Ix4):axisRead 0 (eAxis i)=row (eAxis i):=by
    change axisRead 0 (eAxis i)=(eAxis i) 0
    fin_cases i <;> norm_num [axisRead,eAxis]
  change axisRead 0 w=row w
  rw [←sum_smul_eAxis w]
  simp only [map_sum,map_smul,h]

/-- Physical ambient estimates of the actual fixed-alpha extreme
receiver. Every quantity is transferred from the same raw charged
writer of the original metric; no independently normalized
inverse, clock, frame, or stationary vector is used. -/
theorem c30rTod5_the_fixed_alpha_pull_of_a_true_original_extreme_writer_carries_its_real_open_geometry_uniform_metric_two_jet_and_same_original_Killing_column
    (H:ClassificationInput (M:=M) (S:=S))(X:ℝ→E→M)(T:ℝ→E→E)
    (a:OpenPartialHomeomorph C Ω)(Φ:C×ℝ→C)(V:∀y:C,TangentSpace I₂ y)
    (Fs:ContMDiff (ModelWithCorners.prod I₂ RModel) I₂ ∞ Φ)
    (as:ContMDiffOn I₂ I₂ ∞ a a.source)(bs:ContMDiffOn I₂ I₂ ∞ a.symm a.target)
    (zero:∀y,Φ (y,0)=y)(add:∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t))
    (flow:∀y,IsMIntegralCurve (fun t=>Φ (y,t)) V)
    (U W K L:Set E)(Uo:IsOpen U)(Wo:IsOpen W)(Kc:IsCompact K)(WK:W⊆K)(LU:L⊆U)
    (η ν m l C σ:ℝ)(ηp:0<η)(νp:0<ν)(mp:0<m)(lp:0<l)(C0:0≤C)(σ2:σ^2=1):
    let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-1)
    let Ψi:=c30rTod5OriginalFixedAlphaCoordinateChange a Φ (-(-1:ℝ))
    let Y:=fun ε=>X ε∘Ψ
    let Tα:=fun ε z=>fderiv ℝ Ψi (Ψ z) (T ε (Ψ z))
    let Q:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) H.g
    let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (Y ε) H.g
    K⊆c30rTod5OriginalFixedAlphaCoordinateRoom a Φ (-1)→MapsTo Ψ K L→
    (∀ε∈Ioo (0:ℝ) η,ContMDiffOn NativeSpaceTimeModel STModel ∞ (X ε) U ∧ MapsTo (X ε) U H.outside)→
    (∀ε∈Ioo (0:ℝ) η,∀z∈U,IsUnit (Q ε z).det)→
    (∀ε∈Ioo (0:ℝ) η,∀z∈L,(Q ε z).det≤ -ν ∧ ((Q ε z)⁻¹) 0 0≤ -l)→
    (∀ε∈Ioo (0:ℝ) η,∀i j:Ix4,∀n:ℕ,n≤2→∀z∈L,
      ‖iteratedFDeriv ℝ n (fun w=>Q ε w i j) z‖≤C)→
    (∀ε∈Ioo (0:ℝ) η,∀z∈K,
      let p:=Ψ z
      let u:=c30rTod5CanonicalTravelSlots z
      let β:=Φ (a.symm u.2.2,-(u.2.1*u.1))
      let w:Ω:=mfderiv I₂ I₂ a β (V β)
      let v:=originalSharpExtremeTimeMinusDriftTangent u.2.1 w
      let k:=mfderiv NativeSpaceTimeModel STModel (X ε) p v
      H.g (X ε p) k k≤ -m ∧
      mfderiv NativeSpaceTimeModel STModel (X ε) p (T ε p)=H.T (X ε p) ∧
      axisRead 0 (T ε p)=ε*σ ∧ ‖T ε p‖≤C)→
    ∃B≥0,∃B₁≥0,∃v>0,∃D≥0,
      ∀ε∈Ioo (0:ℝ) η,
        ContMDiffOn NativeSpaceTimeModel STModel ∞ (Y ε) W ∧ MapsTo (Y ε) W H.outside ∧
        (∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G ε z i j) W) ∧
        (∀i j:Ix4,∀n:ℕ,n≤2→∀z∈W,‖iteratedFDeriv ℝ n (fun w=>G ε w i j) z‖≤B)∧
        ∀z∈W,(G ε z).det≤ -v ∧ (G ε z).transpose=G ε z ∧
          (∃L:E≃L[ℝ]E,∀v w,chartB (G ε) z v w=graphMinkowskiPair (L v) (L w)) ∧
          G ε z 0 0≤ -m ∧ l≤graphActualClockSquare (G ε) (axisRead 0) z ∧
          graphMatrixPrice (G ε z)⁻¹ B₁ ∧ ‖(G ε z)⁻¹‖≤B₁ ∧
          mfderiv NativeSpaceTimeModel STModel (Y ε) z (Tα ε z)=H.T (Y ε z) ∧
          |Tα ε z 0|≤ε ∧ ‖Tα ε z‖≤D:=by
  intro Ψ Ψi Y Tα Q G kr map XS det price qj raw
  have pU:MapsTo Ψ W U:=fun z h=>LU (map (WK h))
  obtain ⟨Oo,_,ψ,_,_,_,_⟩:=
    c30rTod5_the_actual_extreme_fixed_alpha_rechart_is_smooth_with_its_true_inverse_and_keeps_the_original_time_and_radius
      a Φ (-1) Fs as bs zero add
  have Uψ:ContMDiffOn NativeSpaceTimeModel NativeSpaceTimeModel ∞ Ψ W:=
    contMDiffOn_iff_contDiffOn.mpr (ψ.mono (WK.trans kr))
  have qs(ε:ℝ)(eε:ε∈Ioo (0:ℝ) η)(i j:Ix4):ContDiffOn ℝ ∞ (fun z=>Q ε z i j) U:=
    rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor (X ε) H.g H.g_smooth U Uo (XS ε eε).1 i j
  let Aroom:=c30rTod5OriginalFixedAlphaCoordinateRoom a Φ (-1)
  let F:=Aroom∩Ψ ⁻¹' U
  have Fo:IsOpen F:=by
    rw [_root_.isOpen_iff_mem_nhds]
    intro z zF
    have a:Aroom∈𝓝 z:=Oo.mem_nhds zF.1
    have c:=ψ.continuousOn.continuousAt a
    exact inter_mem a (c (Uo.mem_nhds zF.2))
  have kF:K⊆F:=fun z hz=>⟨kr hz,LU (map hz)⟩
  obtain ⟨B,B0,gJ⟩:=
    c30rTod5_the_same_original_fixed_alpha_spacetime_pull_has_one_uniform_two_jet_price_on_each_compact_comparison_window
      H.g X a Φ (-1) Fs as bs zero add F U K L Fo Uo Kc kF LU (fun _ h=>h.1) η C C0
      (fun _ h=>h.2) map qs det qj
  have box:∀ε∈Ioo (0:ℝ) η,∀z∈K,graphMatrixPrice (G ε z) B:=by
    intro ε eε z h i j
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using (gJ ε eε i j 0 (by norm_num) z h)
  obtain ⟨ν₀,νp₀,B₁,B₁0,inv⟩:=
    c30rTod5_the_actual_original_extreme_determinant_margin_and_two_jet_prices_give_all_inverse_slots_after_its_true_fixed_alpha_change
      H.g X a Φ (-1) Fs as bs zero add K Kc B η ν ηp νp kr
      (fun ε ep z h=>(price ε ep _ (map h)).1) box
  obtain ⟨D,D0,trans⟩:=
    c30rTod5_the_same_real_fixed_alpha_writer_reads_the_genuine_original_generator_with_same_small_clock_and_uniform_legs
      H.T X T a Φ (-1) Fs as bs zero add K Kc η C C0 kr
      (fun ε ep z h=>⟨((XS ε ep).1.contMDiffAt (Uo.mem_nhds (LU (map h)))).mdifferentiableAt (by simp),
        (raw ε ep z h).2.1,(raw ε ep z h).2.2.2⟩)
  refine ⟨B,B0,B₁,B₁0,ν₀,νp₀,D,D0,?_⟩
  intro ε ep
  have ys:ContMDiffOn NativeSpaceTimeModel STModel ∞ (Y ε) W:=(XS ε ep).1.comp Uψ pU
  have into:MapsTo (Y ε) W H.outside:=(XS ε ep).2.comp pU
  refine ⟨ys,into,fun i j=>rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor
    (Y ε) H.g H.g_smooth W Wo ys i j,fun i j n hn z h=>gJ ε ep i j n hn z (WK h),?_⟩
  intro z h
  have zk:=WK h
  have lK:=map zk
  have XD:=((XS ε ep).1.contMDiffAt (Uo.mem_nhds (LU lK))).mdifferentiableAt (by simp)
  have ik:=inv ε ep z zk
  have neg:(G ε z).det<0:=ik.1.trans_lt (neg_lt_zero.mpr νp₀)
  obtain ⟨sym,frame⟩:=c30rTod5_the_genuine_original_nondegenerate_metric_pull_of_a_true_physical_writer_carries_its_own_full_Lorentz_frame
    H (Y ε) z (isUnit_iff_ne_zero.mpr neg.ne)
  have ⟨_,clock,vert,_⟩:=c30rTod5_the_same_already_scaled_extreme_native_timelike_drift_and_inverse_clock_pay_both_margins_in_its_actual_fixed_alpha_room
    H.g (X ε) a Φ V Fs as bs zero add flow z m l mp (kr zk) XD
    ((price ε ep _ lK).1.trans_lt (neg_lt_zero.mpr νp)) (price ε ep _ lK).2 (raw ε ep z zk).1
  have nB:‖(G ε z)⁻¹‖≤B₁:=by
    rw [Matrix.norm_le_iff B₁0]
    intro i j
    rw [Real.norm_eq_abs]
    exact ik.2 i j
  have tg:=trans ε ep z zk
  have leg:|Tα ε z 0|≤ε:=by
    rw [←tod5_the_physical_stationary_first_axis_is_the_literal_written_time_column,tg.2.1,(raw ε ep z zk).2.2.1,abs_mul,abs_of_pos ep.1]
    have s:|σ|=1:=by rw [←Real.sqrt_sq_eq_abs,σ2,Real.sqrt_one]
    rw [s,mul_one]
  exact ⟨ik.1,sym,frame,vert,clock,ik.2,nB,tg.1,leg,tg.2.2.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_fixed_alpha_pull_of_a_true_original_extreme_writer_carries_its_real_open_geometry_uniform_metric_two_jet_and_same_original_Killing_column
