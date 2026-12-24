import C30RSeatEndsTheUniformTrueInversePriceOfTheChosenPositiveGravityClockHoldsOnItsEntireActualStationarySaturationForAllCanonicalErnstParameters
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.RestHarmonic ClassificationInput
open scoped BigOperators Matrix ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S C K:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][CompactSpace C]





/-- Invert the 4x4 matrix in a true stationary-transported physical
coordinate frame at the *specified* registered event. The frame serves
all deformation parameters and all real stationary times. -/
def OriginalCountedEventHasUniformAllTimeCanonicalInverseClock
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H)(time:M→ℝ)
 (write:ℝ→C→M):Prop:=
 ∃d m:ℝ,0<d ∧ 0<m ∧ ∀r∈Ioo (0:ℝ) d,∀y:C,∃(X:E→M)(z:E),X z=write (-Real.log r) y ∧
 ∀v:ℝ,time (H.flow.eval v (write (-Real.log r) y))=v ∧ ∀s∈Icc (0:ℝ) 1,
 let G:=restMassActualNativeSpacetimeTensorPull (H.flow.eval v∘X) (c30rGlobalSharpTensor Qe s) z
 G.det<0 ∧ c30rTod5ActualClockDualSquare G (chartPartial (time∘(H.flow.eval v∘X)) z)≤ -m/r^2

theorem every_deep_registered_clock_zero_point_reads_the_same_uniform_inverse_square_on_its_whole_true_orbit_from_the_original_finite_physical_rim
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H)
 {K:Type*}[TopologicalSpace K](θ:∀i:K,OpenPartialHomeomorph K Ω)(X:K→E→M)(O:K→Set E)(time:M→ℝ)
 (event:ℝ→K→M)(μ ν:ℝ)(write:ℝ→C→M)(mark:C→K)
 (eq:∀r>0,∀y,event r (mark y)=write (-Real.log r) y)
 (allT:OriginalAllTimeSharpTerminalClockTube H θ X O (c30rGlobalSharpTensor Qe) time event μ ν):
 OriginalCountedEventHasUniformAllTimeCanonicalInverseClock Qe time write:=by
 obtain ⟨N,V,d,m,dp,mp,vo,covers,unit⟩:=allT
 refine ⟨d,m,dp,mp,?_⟩
 intro r hr y
 obtain ⟨i,hi,live⟩:=covers (mark y)
 obtain ⟨oz,id,P⟩:=unit i hi (mark y) live r hr
 refine ⟨X i,_,id.trans (eq r hr.1 y),?_⟩
 intro v
 exact ⟨by rw [←eq r hr.1 y];exact (P v).1,(P v).2⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_deep_registered_clock_zero_point_reads_the_same_uniform_inverse_square_on_its_whole_true_orbit_from_the_original_finite_physical_rim
