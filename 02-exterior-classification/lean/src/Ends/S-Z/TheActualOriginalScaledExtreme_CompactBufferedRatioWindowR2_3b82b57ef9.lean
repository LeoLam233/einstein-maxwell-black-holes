import C30RSeatEndsTheActualZeroGravityComparisonClockHasItsSameExactUnperturbedInverseTimeColumnAtEveryPositiveRatioAndItsOwnOriginalLaunchAngleR3
import C30RSeatEndsSmallSymmetricLogarithmicTiltsOfTheActualScaledExtremeClockStayInsideOneTrueDualConeOnAnyCompactPositiveRatioRoomUniformlyForAllMaterialTimesR2
import C30RSeatEndsTheActualScaledComparisonClockPlusAnyRealLogarithmicTiltHasItsTrueDifferentialAndStrictOriginalOrientationOnEveryPhysicalDegenerateWriterR2
open Set Filter Function Matrix MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod4 WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "D" => originalNHNativeAngularDerivative
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold PC ∞ C]
 [T2Space C][CompactSpace C][Nonempty C][SecondCountableTopology C][MeasurableSpace C][BorelSpace C]

local notation "Z" => actualNHSpacetimePhase Y


theorem the_original_physical_scaled_comparison_time_and_every_sufficiently_small_logarithmic_tilt_have_one_common_timelike_margin_on_the_entire_real_time_line_of_any_compact_positive_ratio_window
 [PreconnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (Γ:C→ℝ)(gs:ContMDiff PC RModel ∞ Γ)(gp:∀x,0<Γ x)(pde:ActualOriginalScreenSolenoidalDensity A Γ)
 (radial:OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ)(W:(x:C)→TangentSpace PC x)(Φ:C×ℝ→C)
 (read:∀i y:C,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))
 (sm:ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)(init:∀x,Φ (x,0)=x)
 (ic:∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)(grp:∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))
 (inv:∀s y,Γ (Φ (y,s))=Γ y)
 (iso:∀s x,∀u v:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
  (mfderiv PC PC (fun z=>Φ (z,s)) x u) (mfderiv PC PC (fun z=>Φ (z,s)) x v)=actualOriginalChargedTangentGram A x u v)
 (static:OriginalActualCorotatingChargedGaussianMetric A Γ Φ)


 (time:M→ℝ)(up:Bool)(width:ℝ)(widthPos:0<width)
 (native:∀r∈Ioo (0:ℝ) width,∀v y,time (j r (v,y))=orientedStationaryTime up (v+Γ y/r))
 (i:C)(K:Set (ℝ×Y))(kc:IsCompact K)(sub:K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Y i i) (A i).d)
 (jets:let π:=fun q:E=>(axisRead 1 q,chargedGaussianAngleProjection q)
   let X:=originalChargedScaledCorotatingEvent j i Γ Φ
   ∃δ>0,∀a b:Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) δ,∀z∈π ⁻¹' K,
   |restMassActualNativeSpacetimeTensorPull (X ε) H.g z a b-actualCorotatingLimitingMetric A Γ W Φ i z a b|≤B*ε):
 ∃η>0,∃c>0,∃m>0,∀ε∈Ioo (0:ℝ) η,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈K→
 ∀slope:ℝ,|slope|≤c→
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ ε
 let G:=restMassActualNativeSpacetimeTensorPull X H.g z
 let σ:ℝ:=if up then 1 else -1
 let h:=fun q:E=>ε*σ*time (X q)+slope*Real.log (ε*axisRead 1 q)
 G.det<0 ∧ c30rTod5ActualClockDualSquare G (chartPartial h z)≤ -m ∧
 ∀v:E,axisRead 0 v=1→axisRead 1 v=0→fderiv ℝ h z v=1:=by
 classical
 let π:=fun q:E=>(axisRead 1 q,chargedGaussianAngleProjection q)
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let G:=fun (ε:ℝ)=>restMassActualNativeSpacetimeTensorPull (X ε) H.g
 let U:=Ioi (0:ℝ)×ˢMetric.ball (chartAt Y i i) (A i).d
 obtain ⟨L,lc,lim,dual⟩:=the_original_corotating_charged_Gaussian_metric_has_its_true_spatially_continuous_limit_and_its_exact_strict_inverse_time_column_at_all_positive_launch_ratios A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso static i
 obtain ⟨δ,dp,rate⟩:=jets
 have price(a b:Ix4):∃B≥0,∀ε∈Ioo (0:ℝ) δ,∀z:E,∀h:π z∈K,|G ε z a b-L (π z) a b|≤B*ε:=by
    obtain ⟨B,Bp,est⟩:=rate a b
    refine ⟨B,Bp,?_⟩
    intro ε er z hz
    have h:=est ε er z hz
    rw [lim z (sub hz)] at h
    exact h
 obtain ⟨ε₀,εp,c,cp,m,mp,_,bound⟩:=one_compact_positive_ratio_and_angular_window_controls_every_true_logarithmic_tilt_of_the_entire_scaled_clock_for_both_signs_and_all_material_times K kc (fun q h=>(sub h).1) L (lc.mono sub) (fun q h=>by
   obtain ⟨hdet,eq⟩:=dual q (sub h)
   refine ⟨hdet,?_⟩
   rw [eq]
   exact neg_neg_of_pos (one_div_pos.mpr (mul_pos (gp _) (sq_pos_of_pos (sub h).1)))) G δ dp price
 obtain ⟨Amax,hA⟩:=(isCompact_range gs.continuous).bddAbove
 obtain ⟨rmax,hr⟩:=(kc.image (continuous_fst : Continuous (fun q:ℝ×Y=>q.1))).bddAbove
 let Cmax:=(max Amax 0+1)*(max rmax 0+1)
 have ap:0<max Amax 0+1:=by have h:=le_max_right Amax (0:ℝ);linarith
 have rp:0<max rmax 0+1:=by have h:=le_max_right rmax (0:ℝ);linarith
 have Cp:0<Cmax:=mul_pos ap rp
 refine ⟨min ε₀ (width/Cmax),lt_min εp (div_pos widthPos Cp),c,cp,m,mp,?_⟩
 intro ε er z h slope sl X₀ G₀ σ h₀
 have hq:π z∈K:=h
 have rpos:0<axisRead 1 z:=(sub hq).1
 have target:chargedGaussianAngleProjection z∈(chartAt Y i).target:=(A i).sub ((A i).ball (Metric.ball_subset_closedBall (sub hq).2))
 let y:=(chartAt Y i).symm (chargedGaussianAngleProjection z)
 have ha:Γ y≤max Amax 0+1:=((hA ⟨y,rfl⟩).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
 have hb:axisRead 1 z≤max rmax 0+1:=((hr (mem_image_of_mem Prod.fst hq)).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
 have limr:Γ y*(ε*axisRead 1 z)<width:=by
   calc
    _=ε*(Γ y*axisRead 1 z):=by ring
    _≤ε*Cmax:=mul_le_mul_of_nonneg_left (mul_le_mul ha hb rpos.le ap.le) er.1.le
    _<width:=(lt_div_iff₀ Cp).mp (er.2.trans_le (min_le_right _ _))
 have actual:=the_genuine_density_normalized_comparison_clock_with_its_actual_log_radius_has_the_exact_tilted_native_row_and_takes_value_one_on_every_unit_time_tangent_of_zero_radial_speed j time up Γ gs.continuous gp Φ inv width native i ε er.1 z rpos target limr slope
 have price₀:=bound ε ⟨er.1,er.2.trans_le (min_le_left _ _)⟩ z hq slope sl
 exact ⟨price₀.1,by rw [show chartPartial h₀ z=stationTime+slope • originalExtremeScaledRatioLogRow (axisRead 1 z) from actual.2.1]; exact price₀.2,actual.2.2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_physical_scaled_comparison_time_and_every_sufficiently_small_logarithmic_tilt_have_one_common_timelike_margin_on_the_entire_real_time_line_of_any_compact_positive_ratio_window
