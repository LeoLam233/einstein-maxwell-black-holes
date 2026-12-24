import C30RSeatEndsEveryBoundedRepresentativeOfTheLogarithmicMaterialPhaseReadsExactlyTheSameIntrinsicLimitingMetricAndFaradayTensorOnTheActualNormalizedCorotatingAnnulusR5
import C30RSeatEndsTheLimitingTensorOnTheActualNormalizedChargedAnnulusHasExactlyTheStaticTimeMetricWithItsOriginalDensityAndItsOwnRotatingAngularVelocityOnTheTrueLaunchCoordinatesR3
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

theorem the_common_metric_of_the_original_physical_normalized_zero_gravity_annulus_is_the_explicit_static_time_form_with_the_true_corotating_angular_velocity_in_each_original_launch_chart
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
 (i:C)(z:E)(rp:0<axisRead 1 z)(own:chargedGaussianAngleProjection z∈Metric.ball (chartAt Y i i) (A i).d):
 ∀a b:Ix4,actualCorotatingLimitingMetric A Γ W Φ i z a b=
 actualNHDegenerateStaticTimeModel (originalChargedAngularGram (A i).A (chargedGaussianAngleInjection (chargedGaussianAngleProjection z)))
  (Γ ((chartAt Y i).symm (chargedGaussianAngleProjection z))) (axisRead 1 z)
  (chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chargedGaussianAngleProjection z)) (originalLinearPhaseReading (eAxis a)) (originalLinearPhaseReading (eAxis b)):=by
 let y:=(chartAt Y i).symm (chargedGaussianAngleProjection z)
 let k:=Φ (y,-Real.log (axisRead 1 z))
 have here:k∈(chartAt Y k).source:=mem_chart_source _ _
 have bk:chartAt Y k k∈Metric.ball (chartAt Y k k) (A k).d:=Metric.mem_ball_self (A k).positive.2
 have launch:= (A i).sub ((A i).ball (Metric.ball_subset_closedBall own))
 have corner:nativeAnnularAngle i Φ 0 z=k:=by simp only [nativeAnnularAngle,zero_sub];rfl
 have same:=(the_true_limiting_metric_and_Faraday_tensor_of_the_actual_corotating_launch_annulus_are_the_same_in_every_bounded_phase_and_its_own_genuine_receiving_angle_room A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso i k 0 z rp launch (corner.symm ▸ here) (corner.symm ▸ bk)).1
 intro a b;rw [←same]
 exact the_actual_zero_constant_phase_corotating_receiver_has_exactly_the_static_time_model_of_the_same_material_label_in_its_own_original_spacetime_coordinates A Γ gs W Φ sm ic inv static i k z rp own here bk a b
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_common_metric_of_the_original_physical_normalized_zero_gravity_annulus_is_the_explicit_static_time_form_with_the_true_corotating_angular_velocity_in_each_original_launch_chart
