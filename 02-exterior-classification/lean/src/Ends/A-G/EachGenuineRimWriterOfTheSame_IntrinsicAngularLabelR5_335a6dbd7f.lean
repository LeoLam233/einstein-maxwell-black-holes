import C30RSeatEndsTheMatchedHarmonicAndAllActualNormalizedRimClocksReadTheSameOpenCutSidesAndLiteralDepthsBeforeAnyHomology
import C30RSeatEndsTheOuterAndTheUnchangedDistinctPhysicalRimProductsOfAWholeMeasuredOrbitCutGiveEachOfTheirNativeOneCyclesAnActualModTwoFillingR2
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
universe uΩ vΩ
variable {M:Type uΩ}{S:Type vΩ}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]


open MeasureTheory
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin


local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
theorem every_original_inner_end_of_the_same_global_retained_physical_clock_has_all_of_its_own_angular_mod_two_cycles_filled_without_rechoosing_the_marked_section
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {τ:ℝ}{I:Type*}[Finite I]{Z:I→Type uΩ}[∀i,TopologicalSpace (Z i)]
 (adm:RestActualOriginalPhysicalEndReceipt H τ)
 {old:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option I)}
 (W:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm («Y»:=Z i) old (some i))(J₀:∀i:I,ℝ→Z i→M)
 (matched:C30RTod5ActualClockMatchingTheSamePhysicalEndPairAndRetainingTheOriginalHarmonicDomains adm W J₀):
 ∀ (i:I)(base:Z i)(z:NativeChain (Z i) 1),nativeDel1 (Z i) z=0→∃w:NativeChain (Z i) 2,nativeDel2 (Z i) w=z:=by
 obtain ⟨C,outer,a,ot,os,od,couple⟩:=the_actual_matched_physical_rim_clocks_and_the_true_harmonic_chart_read_the_sources_and_depths_of_one_finite_orbit_cut adm W J₀ matched
 exact the_same_finite_actual_cut_and_its_genuine_outer_and_inner_logarithmic_writers_fill_every_native_inner_cycle H C outer a
   (fun i=>(W i).chart) (fun i=>(W i).low) ot os od (fun i=>(W i).target) couple
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_original_inner_end_of_the_same_global_retained_physical_clock_has_all_of_its_own_angular_mod_two_cycles_filled_without_rechoosing_the_marked_section
