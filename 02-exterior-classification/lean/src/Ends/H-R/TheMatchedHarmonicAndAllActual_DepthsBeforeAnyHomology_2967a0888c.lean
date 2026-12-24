import C30RTod5TheBareOriginalExteriorAndAllItsActualPhysicalFillsUseOneLiteralCanonicalErnstGaugeAndOriginalADMHarmonicClock
import C30RSeatSpin.OriginalPhysicalTheOriginalQuotientAndItsActualLogarithmicChartsPayTheirOwnBoundaryHomology
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]


open MeasureTheory
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin


local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
universe uΩ
theorem the_actual_matched_physical_rim_clocks_and_the_true_harmonic_chart_read_the_sources_and_depths_of_one_finite_orbit_cut
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {τ:ℝ}{I:Type*}[Finite I]{Z:I→Type uΩ}[∀i,TopologicalSpace (Z i)]
 (adm:RestActualOriginalPhysicalEndReceipt H τ)
 {old:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option I)}
 (W:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm («Y»:=Z i) old (some i))(J₀:∀i:I,ℝ→Z i→M)
 (matched:C30RTod5ActualClockMatchingTheSamePhysicalEndPairAndRetainingTheOriginalHarmonicDomains adm W J₀):
 ∃(C:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) (Option I))
  (outer:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×ActualEndUnitSphere))(a:ℝ),
  outer.target=Ioi a×ˢ(univ:Set ActualEndUnitSphere) ∧ (C.room none:Set _) =outer.source ∧
  C.depth none=(fun q=>(outer q).1) ∧ ∀i:I,(C.room (some i):Set _)=(W i).chart.source ∧
    C.depth (some i)=(fun q=>((W i).chart q).1):=by
 classical
 let Q:=OrbitSpace H.flow H.outside
 letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
 letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
 obtain ⟨C,outer,cart,B,N,t,bp,ot,os,od,_,_,_,_,couple,_⟩:=matched
 exact ⟨C,outer,Real.log B,ot,os,od,fun i=>⟨(couple i).1,(couple i).2.2⟩⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_matched_physical_rim_clocks_and_the_true_harmonic_chart_read_the_sources_and_depths_of_one_finite_orbit_cut
