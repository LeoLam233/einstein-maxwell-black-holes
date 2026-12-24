import C30RSeatEndsTheTrueChargedGaussianLaunchGivesItsActualCompactSafeDiagonalSwitchJetOverEveryUnboundedTimeLineOfItsPhysicalParameterAndRatioAnnulusR5
import C30RSeatEndsTheExactLocalStationaryADMNonlinearSwitchRecoversAnySymmetricTemporalPhysicalModelOnTheDiagonalWithoutAssumingThatTheExteriorCoreHasAlreadyBeenFilled
import C30RSeatEndsTheSameTwoInstalledSmoothEndGermsHaveOneUniformTrueFirstJetOnEveryOriginalChargedExtremeAnnulusWithNoExternalDifferentiabilityOrErrorAssumption
import C30RSeatEndsAnActualTimeIndependentPositivePhysicalRimModelAndItsFixedRatioCutoffHaveACompactSafeSetOfFullSpacetimeFirstJetsOverTheWholeParameterBand
import C30RSeatEndsTheLiteralCutoffOfTheInstalledRadialDoubleInBothGenuinePagesHasOneFixedRatioProfileAndAnActualUniformFirstDerivativeIndependentOfTheLateCut
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ClassificationInput Tod4 WedgeEdge Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)
local notation "B" => (ℝ×Ω)
local notation "Z" => (ℝ×B)

variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]


variable {D T J Lb:Type*}[TopologicalSpace D]{d:D→ℝ}{Ss:Set ℝ}
variable {C₀:ActualPhysicalDoubleChartCover d T SpaceModel}
theorem the_reweighted_degenerate_normal_metric_of_the_genuine_positive_horizon_screen_is_symmetric_at_each_of_its_original_positive_room_points
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (Γ:C→ℝ)(tr:C→ℝ×(ℝ×ℝ))(P:ℝ→C→C)(up:Bool)(i:C)
 (positive:originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i))(s:ℝ)(w:E)
 (inside:chargedGaussianAngleProjection w∈Metric.ball (chartAt Ω i i) (A i).d):
 (show Mat from originalSharpExtremePhysicalLimit A Γ tr P up i s w).transpose=originalSharpExtremePhysicalLimit A Γ tr P up i s w:=by
  let x:=chargedGaussianAngleProjection w
  let g:=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection x)
  have sy:∀u v:Ω,g u v=g v u:=(the_same_two_true_angular_pivots_of_the_original_charged_Gaussian_screen_supply_its_symmetric_positive_bilinear_form_and_its_exact_native_area (A i) positive x inside).1
  have slot(g:Ω→L[ℝ]Ω→L[ℝ]ℝ)(gs:∀u v,g u v=g v u)(G r:ℝ)(W Y:Ω)(s a b ψ:ℝ)(i j:Ix4):
     originalExtremeSharpHorizonSlot g G r W Y s a b ψ i j=originalExtremeSharpHorizonSlot g G r W Y s a b ψ j i:=by
    let f:= -(g Y Y);let l:=(1-s)/(1+s);let Q:=1-l*f
    let u:=(1-f+a^2+b^2)/2;let d:=(u+s*(1-u))^2+((s-1)*ψ/2)^2
    let L:=(d/Q)^(-(2/3):ℝ)*d;let k:=l*(2-l*f)/Q^2
    let v:=originalLinearPhaseReading (eAxis i);let z:=originalLinearPhaseReading (eAxis j)
    let z₁:=v.2.2+(r*v.1) • W;let z₂:=z.2.2+(r*z.1) • W
    change (L*G)*(-r^2*v.1*z.1+v.2.1*z.2.1/r^2)+L*(g z₁ z₂-k*(g Y z₁*g Y z₂))=
           (L*G)*(-r^2*z.1*v.1+z.2.1*v.2.1/r^2)+L*(g z₂ z₁-k*(g Y z₂*g Y z₁))
    rw [gs z₁ z₂];ring
  ext i₁ i₂
  exact slot g sy _ _ _ _ s _ _ _ i₂ i₁

theorem the_genuine_native_nonlinear_Ernst_end_switch_has_a_uniform_full_four_metric_jet_rate_without_assuming_either_a_global_sharp_lapse_or_a_preexisting_filling
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)
 {j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)(Γ:C→ℝ)
 (horizon:C→ℝ×(ℝ×ℝ))(P:ℝ→C→C)(up:Bool)(Φ:C×ℝ→C)(i:C)(K:Set (ℝ×Ω))
 (δ:ℝ)(δp:0<δ):
 let π:E→L[ℝ]ℝ×Ω:=(axisRead 1).prod chargedGaussianAngleProjection
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let raw:=fun (e s:ℝ)=>restMassActualNativeSpacetimeTensorPull (X e) (c30rGlobalSharpTensor Q s)
 let model:=fun s=>originalSharpExtremePhysicalLimit A Γ horizon P up i s
 (∀a b:Ix4,∀I:List Ix4,∃L≥0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,
     |gncActualOrdinaryWord I (fun y=>raw ε s y a b) z-gncActualOrdinaryWord I (fun y=>model s y a b) z|≤L*ε ∧
     ContDiffAt ℝ ∞ (fun y=>raw ε s y a b) z ∧ ContDiffAt ℝ ∞ (fun y=>model s y a b) z)→
 (∀s∈Icc (0:ℝ) 1,∀v∈K,
    let F:Z→Mat:=fun q=>model q.1 (originalChargedNativePhaseVector (0,q.2.1,q.2.2))
    ContDiffAt ℝ ∞ F (s,v) ∧ (F (s,v)).det<0 ∧ ((F (s,v))⁻¹) 0 0<0) →
 IsCompact K → K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Ω i i) (A i).d →
 originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) →
 ∃ε₀>0,∃C₁≥0,∀ε∈Ioo (0:ℝ) ε₀,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,
   ‖actualPhysicalFullMetricJet (fun w=>c30rTod5GenuineNativeTemporalCutoff (raw ε s w) (model s w) (originalPhysicalRatioCutoffProfile false w)) z-
    actualPhysicalFullMetricJet (model s) z‖≤C₁*ε:=by
 classical
 intro π X raw model words safe compact foot screen
 let F:Z→Mat:=fun q=>model q.1 (originalChargedNativePhaseVector (0,q.2.1,q.2.2))
 let c:B→ℝ:=fun x=>Real.smoothTransition (2*(1-x.1))
 have cc:ContDiff ℝ ∞ c:=Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_fst))
 have cEq:originalPhysicalRatioCutoffProfile false=c ∘ π:=rfl
 have me(s:ℝ)(w:E):model s w=F (s,π w):=by
   have rc:axisRead 1 (originalChargedNativePhaseVector (0,(π w).1,(π w).2))=(π w).1:=by
     simp [originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
   have ac:chargedGaussianAngleProjection (originalChargedNativePhaseVector (0,(π w).1,(π w).2))=(π w).2:=by
     ext <;>simp [originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
   funext a b
   simp only [F,model,originalSharpExtremePhysicalLimit,rc,ac]
   rfl
 obtain ⟨J₀,jc,js,jmem⟩:=the_parameter_dependent_physical_model_and_its_own_stationary_ratio_cutoff_supply_one_compact_safe_set_of_all_fully_written_diagonal_switch_jets K compact π F c safe (fun _ _=>cc.contDiffAt)
 obtain ⟨η,ηp,Q₁,qp,cut⟩:=the_actual_installed_ADM_rim_switch_keeps_the_same_uniform_first_jet_error_in_its_real_ratio_coordinates J₀ jc js
 obtain ⟨B₁,bp,bound⟩:=the_same_physical_raw_and_cap_germs_on_an_actual_sharp_extreme_annulus_receive_a_uniform_genuine_first_jet_of_their_installed_tensors_directly_from_the_jointly_smooth_field_words Q A Γ horizon P up Φ i K δ δp words
 have den:0<B₁+1:=by linarith
 refine ⟨min δ (η/(B₁+1)),lt_min δp (div_pos ηp den),Q₁*B₁,mul_nonneg qp bp,?_⟩
 intro ε ep s hs z hz
 have ed:ε∈Ioo (0:ℝ) δ:=⟨ep.1,ep.2.trans_le (min_le_left _ _)⟩
 have small:B₁*ε≤η:=by
   have eq:= (lt_div_iff₀ den).mp (ep.2.trans_le (min_le_right _ _))
   linarith only [eq,ep.1]
 obtain ⟨gd,md,base,first⟩:=bound ε ed s hs z hz (raw ε s) (model s) (Filter.Eventually.of_forall fun _=>rfl) (Filter.Eventually.of_forall fun _=>rfl)
 have ch:originalPhysicalRatioCutoffProfile false=ᶠ[𝓝 z](c∘π):=Filter.EventuallyEq.of_eq cEq
 have cd:ContDiffAt ℝ ∞ (originalPhysicalRatioCutoffProfile false) z:=(cc.comp π.contDiff).contDiffAt.congr_of_eventuallyEq ch
 have jm:=jmem s hs z hz (model s) (originalPhysicalRatioCutoffProfile false) (Filter.Eventually.of_forall (me s)) ch
 have ms:model s z∈genuineTemporalTerminalMatrixRoom:=(js jm).1.1
 have near:∀ᶠ w in 𝓝 z,model s w∈genuineTemporalTerminalMatrixRoom:=md.continuousAt ((the_same_nonlinear_physical_ADM_rim_switch_and_its_actual_first_jet_are_smooth_on_their_own_open_temporal_Lorentz_room.1).mem_nhds ms)
 have v:chargedGaussianAngleProjection z∈Metric.ball (chartAt Ω i i) (A i).d:=(foot hz).2
 have angular:∀ᶠ w in 𝓝 z,chargedGaussianAngleProjection w∈Metric.ball (chartAt Ω i i) (A i).d:=chargedGaussianAngleProjection.continuous.continuousAt (Metric.isOpen_ball.mem_nhds v)
 have diag:(fun w=>c30rTod5GenuineNativeTemporalCutoff (model s w) (model s w) (originalPhysicalRatioCutoffProfile false w))=ᶠ[𝓝 z]model s:=by
   filter_upwards [near,angular] with w hh aa
   exact the_actual_diagonal_end_metric_is_fixed_by_the_nonlinear_lapse_gram_and_shift_interpolation_on_its_own_temporal_room_without_any_assumption_on_the_rest_of_the_core _ _ (isUnit_iff_ne_zero.mpr hh.1.ne)
     (the_reweighted_degenerate_normal_metric_of_the_genuine_positive_horizon_screen_is_symmetric_at_each_of_its_original_positive_room_points A Γ horizon P up i screen s w aa) hh.2
 exact cut (raw ε s) (model s) (originalPhysicalRatioCutoffProfile false) z B₁ ε (gd.differentiableAt (by simp)) (md.differentiableAt (by simp)) (cd.differentiableAt (by simp)) jm diag small base first
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_native_nonlinear_Ernst_end_switch_has_a_uniform_full_four_metric_jet_rate_without_assuming_either_a_global_sharp_lapse_or_a_preexisting_filling
