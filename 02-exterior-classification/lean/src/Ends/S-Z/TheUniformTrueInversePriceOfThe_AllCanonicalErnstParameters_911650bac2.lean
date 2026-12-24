import C30RSeatEndsTheVerySameSharpClockAndItsNegativeInverseSquareAtEveryOriginalHorizonRimRemainUnchangedOnTheEntirePhysicalStationarySaturation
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




/-- All time translates of every physical zero-time event in this rim are
in the very same open material orbit room. The determinant and inverse
clock-square in each translate are computed with the canonical parameter
and the differential of the actual chosen clock; no bound on the time
translation, or on its coordinate norm, occurs. -/
def OriginalAllTimeSharpTerminalClockTube
 (H:ClassificationInput (M:=M) (S:=S))(θ:∀i:C,OpenPartialHomeomorph C Ω)(X:C→E→M)(O:C→Set E)
 (Q:ℝ→(p:M)→TVec p→L[ℝ]TVec p→L[ℝ]ℝ)(time:M→ℝ)(event:ℝ→C→M)(μ ν:ℝ):Prop:=
 ∃(N:Finset C)(V:C→Set C)(d m:ℝ),0<d∧0<m∧(∀i,IsOpen (V i)∧i∈V i∧V i⊆(θ i).source)∧
 (∀y,∃i∈N,y∈V i)∧∀i∈N,∀y∈V i,∀r∈Ioo (0:ℝ) d,
 let z:=c30rTod5LiftArmScreen (θ i y)+r • (μ • eAxis 0+ν • eAxis 1)
 z∈O i ∧ X i z=event r y ∧ ∀v:ℝ,time (H.flow.eval v (event r y))=v ∧ ∀s∈Icc (0:ℝ) 1,
 let writer:=H.flow.eval v∘X i
 let G:=restMassActualNativeSpacetimeTensorPull writer (Q s) z
 G.det<0 ∧ c30rTod5ActualClockDualSquare G (chartPartial (time∘writer) z)≤ -m/r^2

theorem every_true_physical_material_rim_clock_with_its_own_zero_section_has_the_same_uniform_canonical_inverse_square_on_the_entire_time_saturation_of_its_genuine_angular_tube
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 {I Y:Type*}[TopologicalSpace Y](rooms:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I)(i₀:I)
 (W:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y) rooms i₀)(write:ℝ→Y→M)
 (zero:∀s>W.cut,∀y,∃h:write s y∈H.outside,W.chart.symm (s,y)=H.actualOrbitProjection ⟨write s y,h⟩ ∧ W.time.t (write s y)=0)
 (θ:∀i:C,OpenPartialHomeomorph C Ω)(X:C→E→M)(O:C→Set E)(event:ℝ→C→M)(μ ν:ℝ)(mp:0<μ)(np:0<ν)
 (reg:∀i z,z∈O i→0<z 0→0<z 1→ContMDiffAt STModel STModel ∞ (X i) z)
 (register:∀r>0,∀y,∃w,event r y=write (-Real.log r) w)
 (pre:OriginalTrueSharpTerminalClockTube θ X O (c30rGlobalSharpTensor Qe) W.time.t event μ ν):
 OriginalAllTimeSharpTerminalClockTube H θ X O (c30rGlobalSharpTensor Qe) W.time.t event μ ν:=by
 obtain ⟨N,V,d,m,dp,mp',vo,covers,base⟩:=pre
 obtain ⟨uo,sat⟩:=the_actual_time_zero_material_reading_puts_its_same_non_degenerate_angular_rim_and_each_of_its_points_in_the_open_saturation_of_the_original_deep_end_clock adm rooms i₀ W write zero
 refine ⟨N,V,min d (Real.exp (-W.cut)),m,lt_min dp (Real.exp_pos _),mp',vo,covers,?_⟩
 intro i hi y hy r hr z
 obtain ⟨oz,ez,unit⟩:=base i hi y hy r ⟨hr.1,lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
 obtain ⟨w,ew⟩:=register r hr.1 y
 obtain ⟨ow,t₀⟩:=sat r ⟨hr.1,lt_of_lt_of_le hr.2 (min_le_right _ _)⟩ w
 have eq':X i z=write (-Real.log r) w:=ez.trans ew
 rw [←eq'] at ow t₀
 have a:0<z 0:=by simpa [z,c30rTod5LiftArmScreen,eAxis] using mul_pos hr.1 mp
 have b:0<z 1:=by simpa [z,c30rTod5LiftArmScreen,eAxis] using mul_pos hr.1 np
 have smooth:=reg i z oz a b
 refine ⟨oz,ez,?_⟩
 intro v
 have allS:=fun s:ℝ=>the_true_saturated_physical_rim_clock_and_the_canonical_sharp_metric_have_unchanged_actual_differentials_in_every_real_time_translate_of_its_native_chart adm Qe uo W.time (X i) z smooth ow v s
 refine ⟨?_,?_⟩
 · have t:W.time.t (H.flow.eval v (X i z))=v+W.time.t (X i z):=(allS 0).2.1
   rw [t₀,add_zero,ez] at t;exact t
 · intro s hs writer G
   change (restMassActualNativeSpacetimeTensorPull (H.flow.eval v∘X i) (c30rGlobalSharpTensor Qe s) z).det<0 ∧
    c30rTod5ActualClockDualSquare (restMassActualNativeSpacetimeTensorPull (H.flow.eval v∘X i) (c30rGlobalSharpTensor Qe s) z) (chartPartial (W.time.t∘(H.flow.eval v∘X i)) z)≤ -m/r^2
   rw [(allS s).1,(allS s).2.2];exact unit s hs
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_true_physical_material_rim_clock_with_its_own_zero_section_has_the_same_uniform_canonical_inverse_square_on_the_entire_time_saturation_of_its_genuine_angular_tube
