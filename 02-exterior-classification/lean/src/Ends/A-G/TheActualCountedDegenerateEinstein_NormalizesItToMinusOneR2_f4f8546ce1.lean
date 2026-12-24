import C30RSeatEndsAFullyFlatActualCountedChargedHorizonIsCoveredByCenteredSmoothEuclideanWritersOfItsOwnOriginalScreenOnEveryRealAngularOverlapR2
import C30RSeatEndsNormalizingTheActualNegativeGaussianBalanceToMinusOneRescalesOnlyTheSameSolenoidalDensityAndItsOwnPhysicalDriftAndPreservesTheOriginalMetricAndChargeR2
import C30RSeatEndsTheGenuineDegenerateEinsteinMaxwellBalanceOnItsOwnCompactAngleIsNegativeUnlessTheExactSameChargedScreenIsFlatWithZeroDriftChargeAndConstantDensity
import C30RSeatSpin.OriginalPhysicalTheSameOriginalDegenerateChargedScreenCannotBeFlatInEveryActualAngularRoom
open Set Filter Function Matrix MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.StationaryRicci Tod4 WedgeEdge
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

open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
/-- No arbitrary sign choice or presumed spherical identification: the original
screen and original ADM-counted label themselves obstruct the flat equality
case of the field equation. The surviving constant canonically fixes the
normalization of the original lapse density and its own drift. -/
theorem the_actual_compact_simply_connected_counted_Einstein_Maxwell_screen_forces_strictly_negative_balance_and_normalizes_its_genuine_positive_solenoidal_density_and_its_own_physical_drift
 [SimplyConnectedSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)
 (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)
 (g:C→ℝ)(gs:ContMDiff PC RModel ∞ g)(gp:∀z,0<g z)(pde:ActualOriginalScreenSolenoidalDensity A g):
 let B:=fun i:C=>Metric.ball (chartAt Y i i) (A i).d
 ∃a₀:ℝ,a₀<0 ∧ (∀i y,y∈B i→actualNativeHorizonWrittenBalance (A i).A (g ∘ (chartAt Y i).symm) y=a₀) ∧
 let k:=(-a₀)⁻¹;let Γ:=fun y=>k*g y
 0<k ∧ ContMDiff PC RModel ∞ Γ ∧ (∀y,0<Γ y) ∧ ActualOriginalScreenSolenoidalDensity A Γ ∧
 ∀i y,y∈B i→actualNativeHorizonWrittenBalance (A i).A (Γ ∘ (chartAt Y i).symm) y= -1 ∧
 chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) y=k • chargedNativePhysicalDriftVector (A i).A (g ∘ (chartAt Y i).symm) y:=by
 classical
 intro B
 obtain ⟨a₀,bal,cases⟩:=the_global_constant_balance_of_the_true_zero_gravity_end_is_negative_unless_the_very_same_original_positive_screen_is_flat_and_its_drift_and_charge_and_density_differential_vanish A owns g gs gp pde
 have neg:a₀<0:=by
   rcases cases with good|⟨_,_,flat⟩
   · exact good
   · exfalso
     obtain ⟨a,ra⟩:=if_all_the_actual_charged_horizon_screens_are_flat_the_original_counted_label_is_covered_by_centered_smooth_Euclidean_charts_reading_the_same_original_metric_on_all_their_sources A (fun i=>(owns i).1) (fun i y hy=>(flat i y hy).2.2.2 0 0)
     exact the_true_original_compact_simply_connected_charged_screen_does_not_admit_locally_euclidean_coordinates_on_all_its_actual_gaussian_balls A a (fun i=>(ra i).1) (fun i=>(ra i).2.1) (fun i=>(ra i).2.2.1) (fun i=>(ra i).2.2.2.1) (fun i=>(ra i).2.2.2.2)
 exact ⟨a₀,neg,bal,the_actual_same_density_and_its_own_charged_horizon_drift_are_jointly_rescaled_by_the_inverse_negative_balance_to_give_exactly_minus_one_on_every_original_room A g gs gp pde a₀ neg bal⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_compact_simply_connected_counted_Einstein_Maxwell_screen_forces_strictly_negative_balance_and_normalizes_its_genuine_positive_solenoidal_density_and_its_own_physical_drift
