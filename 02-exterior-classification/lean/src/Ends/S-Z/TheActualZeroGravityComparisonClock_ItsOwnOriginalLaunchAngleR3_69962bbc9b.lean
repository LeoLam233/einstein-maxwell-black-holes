import C30RSeatEndsTheActualExtremeCorotatingLimitingMetricIsOneSmoothTimeIndependentFourMatrixInTheSameTrueLaunchAngleAndItsOwnPositiveRatioWithAnActualNegativeDeterminantThroughoutR2
import C30RSeatEndsTheActuallyMeasuredStaticTimeExtremeModelHasItsOwnNegativeDeterminantAndExactInverseClockColumnInTheNativeFourAxesR2
import C30RSeatEndsTheSingleOriginalExtremeGaussianScreenPaysItsPhysicalAreaPositivityAndSymmetryOnEveryGenuineLaunchAngularBallR2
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


theorem the_original_corotating_charged_Gaussian_metric_has_its_true_spatially_continuous_limit_and_its_exact_strict_inverse_time_column_at_all_positive_launch_ratios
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

 (i:C):

 let U:=Ioi (0:ℝ)×ˢMetric.ball (chartAt Y i i) (A i).d
 let π:=fun z:E=>(axisRead 1 z,chargedGaussianAngleProjection z)
 ∃L:(ℝ×Y)→FourMatrix,ContinuousOn L U ∧
   (∀z∈π ⁻¹' U,actualCorotatingLimitingMetric A Γ W Φ i z=L (π z)) ∧
   ∀q∈U,(L q).det<0 ∧ c30rTod5ActualClockDualSquare (L q) stationTime= -(1/(Γ ((chartAt Y i).symm q.2)*q.1^2)):=by
 intro U π
 obtain ⟨L,lc,leq,ld⟩:=the_true_corotating_limiting_four_metric_is_a_single_smooth_function_of_its_same_spatial_ratio_and_launch_angle_everywhere_in_that_positive_native_room
   A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso static i
 refine ⟨L,continuousOn_pi.mpr (fun a=>continuousOn_pi.mpr (fun b=>(lc a b).continuousOn)),leq,?_⟩
 intro q hq
 let z:=originalChargedNativePhaseVector (0,q.1,q.2)
 have yr:axisRead 1 z=q.1:=by simp [z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
 have ya:chargedGaussianAngleProjection z=q.2:=by ext <;>simp [z,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
 have hit:π z=q:=Prod.ext yr ya
 have zp:0<axisRead 1 z:=yr.symm ▸ hq.1
 have live:chargedGaussianAngleProjection z∈Metric.ball (chartAt Y i i) (A i).d:=ya.symm ▸ hq.2
 let f:=(A i).A
 let g:=originalChargedAngularGram f (chargedGaussianAngleInjection (chargedGaussianAngleProjection z))
 let γ:=Γ ((chartAt Y i).symm (chargedGaussianAngleProjection z))
 let w:=chargedNativePhysicalDriftVector f (Γ ∘ (chartAt Y i).symm) (chargedGaussianAngleProjection z)
 obtain ⟨sym,_,_⟩:=the_same_two_true_angular_pivots_of_the_original_charged_Gaussian_screen_supply_its_symmetric_positive_bilinear_form_and_its_exact_native_area (A i) (owns i).1 _ live
 obtain ⟨_,pd,_⟩:=the_limiting_original_four_metric_on_the_true_scaled_corotating_gaussian_annulus_has_exactly_minus_Gamma_squared_times_its_original_screen_determinant
   A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso static i z zp live
 have pos:0<originalSharpAngularGramDet g:=by
   simpa [g,f,originalSharpAngularGramDet,originalChargedAngularGram_apply,chargedTrueScreenG] using pd
 let M:FourMatrix:=fun a b=>actualNHDegenerateStaticTimeModel g γ (axisRead 1 z) w (originalLinearPhaseReading (eAxis a)) (originalLinearPhaseReading (eAxis b))
 have mm:L q=M:=by
   rw [←hit,←leq z (show π z∈U from hit.symm ▸ hq)]
   ext a b
   exact the_common_metric_of_the_original_physical_normalized_zero_gravity_annulus_is_the_explicit_static_time_form_with_the_true_corotating_angular_velocity_in_each_original_launch_chart
      A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso static i z zp live a b
 have exactClock:=(the_true_static_time_extreme_model_written_in_the_original_four_native_axes_has_its_actual_negative_determinant_and_exact_inverse_clock_square
   g w γ (axisRead 1 z) (gp _) zp sym pos).2.2.2
 refine ⟨ld q hq,?_⟩
 rw [mm]
 calc
  c30rTod5ActualClockDualSquare M stationTime= -(1/(γ*(axisRead 1 z)^2)):=exactClock
  _= _:=by simp only [γ,yr,ya]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_corotating_charged_Gaussian_metric_has_its_true_spatially_continuous_limit_and_its_exact_strict_inverse_time_column_at_all_positive_launch_ratios
