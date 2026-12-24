import C30RSeatEndsTheTrueHorizontalTimeDirectionOfTheSameExtremeRankOneMetricHasItsStrictNegativeSquareAndItsActualMovingAngularLegForEveryPositiveRadiusR2
import C30RSeatEndsTheOriginalDegenerateCanonicalSharpScreenHasZeroGenuineAngularDivergenceAndItsPhysicalStationaryHorizontalSectionsHaveZeroMeanCurvatureAtEveryParameterR4
import C30RSeatEndsTheAngularAreaAndTrueHorizontalNormalDensityOfAllCanonicalErnstParametersBelongToTheExactFourMetricInTheActualOriginalDegenerateCorotatingEventR2
namespace EMClassification.C30RSeatEnds
open WedgeEdge Tod3.StationaryRicci Tod3.StationaryPrimitive
open Set Filter Topology Function ClassificationInput Tod4 Tod3.ChartCovariance
open scoped Manifold Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,Ω)

local notation "Ω₃" => (ℝ×(ℝ×ℝ))

variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold PC ∞ C]
open Matrix
open scoped Matrix
/-- Evaluate at any positive ratio, any time and true launch angle of
the original Gaussian room. The four matrix slots and the physical
angular components here refer to exactly the same A, Γ and counted action. -/
theorem the_same_actual_canonical_extreme_model_has_its_physical_negative_time_minus_drift_line_with_exact_square_everywhere_in_the_true_co_rotating_launch_room
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}(A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i))
 (Γ:C→ℝ)(gp:∀x,0<Γ x)(horizon:C→(ℝ×(ℝ×ℝ)))(P:ℝ→C→C)(up:Bool)
 (i:C)(s:ℝ)(ss:s∈Icc (0:ℝ) 1)(z:E)(xp:0<axisRead 1 z)(live:chargedGaussianAngleProjection z∈Metric.ball (chartAt Ω i i) (A i).d):
 let e:=chartAt Ω i
 let y:=chargedGaussianAngleProjection z
 let r:=axisRead 1 z
 let g:=originalChargedAngularGram (A i).A (chargedGaussianAngleInjection y)
 let V0:=fderiv ℝ (fun q:ℝ×Ω=>e (P (orientedStationaryTime up q.1) (e.symm q.2))) (0,y) (1,0)
 let w:=chargedNativePhysicalDriftVector (A i).A (Γ∘e.symm) y
 let pot:=horizon (e.symm y)
 let L:=actualExtremeSharpCanonicalAngularWeight s (g V0 V0) pot.1 pot.2.1 pot.2.2
 let u:=originalSharpExtremeTimelikeLine r w
 let M:Matrix Ix4 Ix4 ℝ:=originalSharpExtremePhysicalLimit A Γ horizon P up i s z
 (M *ᵥ u=fun k=>if k=0 then -(L*Γ (e.symm y)*r^2) else 0) ∧
 frameTwoEval M u u= -(L*Γ (e.symm y)*r^2) ∧ frameTwoEval M u u<0:=by
 intro e y r g V0 w pot L u M
 let S:=L • c30rTod5NativeSharpEndScreen g V0 ((1-s)/(1+s))
 have eq:M=fun a b=>actualNHDegenerateStaticTimeModel S (L*Γ (e.symm y)) r w (originalLinearPhaseReading (eAxis a)) (originalLinearPhaseReading (eAxis b)):=funext (fun a=>funext (the_explicit_canonical_extreme_limit_on_this_original_corotating_writer_is_the_same_metric_whose_actual_area_and_horizontal_normal_density_are_computed A Γ horizon P up i s z a))
 have pos:= (the_same_two_true_angular_pivots_of_the_original_charged_Gaussian_screen_supply_its_symmetric_positive_bilinear_form_and_its_exact_native_area (A i) (owns i) y live).2.1
 have qpos:0≤g V0 V0:=by
   by_cases h:V0=0
   · simp [h]
   · exact (pos _ h).le
 have lp:0<L:=(the_same_nonnegative_stationary_norm_and_original_three_angular_Ernst_fields_give_smooth_positive_true_area_and_horizontal_slice_density_multipliers s ss (fun _=>g V0 V0) (fun _=>pot.1) (fun _=>pot.2.1) (fun _=>pot.2.2) (fun _=>Γ (e.symm y)) y qpos (gp _) contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const).1
 rw [eq]
 exact the_lapse_scaled_time_line_with_its_genuine_negative_angular_drift_has_exact_negative_square_in_the_full_degenerate_Ernst_model S (L*Γ (e.symm y)) r w (mul_pos lp (gp _)) xp
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_canonical_extreme_model_has_its_physical_negative_time_minus_drift_line_with_exact_square_everywhere_in_the_true_co_rotating_launch_room
