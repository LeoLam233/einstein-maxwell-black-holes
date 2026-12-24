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
theorem the_lapse_gram_shift_interpolation_of_the_actual_physical_double_has_a_uniform_full_first_jet_remainder_on_its_extreme_ratio_annulus_for_all_real_times_and_all_genuine_cuts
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
 IsCompact K →
 ∃ε₀>0,∃C₁≥0,∀ε∈Ioo (0:ℝ) ε₀,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,
 ∀(W:C30RTod5PhysicalRawAndModelSource C₀ Ss J Lb)(j₁:J)(ℓ:Lb),W.kind j₁=.switch ℓ → s∈Ss →
 ∀(pts:E→ActualFillingDouble d)(Jac:E→Mat),
 let pos:=fun w:E=>C₀.chart (W.home j₁) (pts w)
 let pull:=fun (U:SpaceModel→Mat) (w:E)=>(Jac w).transpose*U (pos w)*Jac w
 let G:=pull (W.G j₁ s)
 let M₁:=pull (W.M j₁ s)
 let live:=pull (W.signedPhysicalSeed.wholeGenuineFamily.actualTensor s (W.home j₁))
 let χ:=fun w:E=>W.cut j₁ (pos w)
 (∀ᶠ w in 𝓝 z,pts w∈W.room j₁ ∧ IsUnit (Jac w).det ∧ Jac w 0 0≠0 ∧ ∀b:Ix3,Jac w 0 b.succ=0) →
 G=ᶠ[𝓝 z]raw ε s → M₁=ᶠ[𝓝 z]model s → χ=ᶠ[𝓝 z]originalPhysicalRatioCutoffProfile false →
 ‖actualPhysicalFullMetricJet live z-actualPhysicalFullMetricJet (model s) z‖ ≤ C₁*ε:=by
 classical
 intro π X raw model words safe compact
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
 intro ε ep s hs z hz W j₁ ℓ switch sS pts Jac pos pull G M₁ live χ area gr mr cr
 have ed:ε∈Ioo (0:ℝ) δ:=⟨ep.1,ep.2.trans_le (min_le_left _ _)⟩
 have small:B₁*ε≤η:=by
   have eq:= (lt_div_iff₀ den).mp (ep.2.trans_le (min_le_right _ _))
   linarith only [eq,ep.1]
 obtain ⟨gd,md,base,first⟩:=bound ε ed s hs z hz G M₁ gr mr
 have ch:χ=ᶠ[𝓝 z](c∘π):=cr.trans (Filter.EventuallyEq.of_eq cEq)
 have cd:ContDiffAt ℝ ∞ χ z:=(cc.comp π.contDiff).contDiffAt.congr_of_eventuallyEq ch
 have Jm:=jmem s hs z hz M₁ χ (mr.trans (Filter.Eventually.of_forall (me s))) ch
 have both:∀ᶠ w in 𝓝 z,live w=c30rTod5GenuineNativeTemporalCutoff (G w) (M₁ w) (χ w) ∧ c30rTod5GenuineNativeTemporalCutoff (M₁ w) (M₁ w) (χ w)=M₁ w:=by
   filter_upwards [area] with w hw
   exact the_installed_physical_double_in_its_real_signed_switch_room_reads_the_nonlinear_ADM_formula_in_its_original_scaled_coframe W j₁ ℓ switch s sS (pts w) hw.1 (Jac w) hw.2.1 (Jac w 0 0) hw.2.2.1 rfl hw.2.2.2
 have written:live=ᶠ[𝓝 z](fun w=>c30rTod5GenuineNativeTemporalCutoff (G w) (M₁ w) (χ w)):=both.mono (fun _ x=>x.1)
 have diag:(fun w=>c30rTod5GenuineNativeTemporalCutoff (M₁ w) (M₁ w) (χ w))=ᶠ[𝓝 z]M₁:=both.mono (fun _ x=>x.2)
 have Jet(U V:Cov2)(same:U=ᶠ[𝓝 z]V):actualPhysicalFullMetricJet U z=actualPhysicalFullMetricJet V z:=by
   apply Prod.ext
   · exact same.self_of_nhds
   · funext a;exact congrArg (fun L:E→L[ℝ]Mat=>L (eAxis a)) same.fderiv_eq
 rw [Jet _ _ written,←Jet _ _ mr]
 exact cut G M₁ χ z B₁ ε (gd.differentiableAt (by simp)) (md.differentiableAt (by simp)) (cd.differentiableAt (by simp)) Jm diag small base first
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_lapse_gram_shift_interpolation_of_the_actual_physical_double_has_a_uniform_full_first_jet_remainder_on_its_extreme_ratio_annulus_for_all_real_times_and_all_genuine_cuts
