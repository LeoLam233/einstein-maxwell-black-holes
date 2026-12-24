import C30RSeatEndsTheSingleExtremeTerminalClockPacketCarriesTheSamePositiveSolenoidalDensityTheSameActualCorotationAndTheSameOriginalMetricAndFaradayJetsAsItsPhysicalZeroSectionR2
import C30RSeatEndsOneFiniteFamilyOfActualCompactAngularReceiversCarriesACommonPositivePressureMarginAndUniformFullFirstJetConstantForBothSidesOfTheSamePhysicalSwitch
namespace EMClassification.Tod4
open C30RSeatEnds
open Set Filter Function Topology
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod3.StationaryRicci Tod3.StationaryPrimitive Tod3.ChartCovariance Tod4 WedgeEdge
open scoped Topology Manifold ContDiff
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
def TheActualSameNativeExtremeClockHasBothLogarithmicTiltsInsideItsConcaveTimeConeOverThisCompactRadialAndAngularWindow
 {H:ClassificationInput (M:=M) (S:=S)} {C:Type*}[TopologicalSpace C][ChartedSpace Y C](j:ℝ→ℝ×C→M)(time:M→ℝ)(up:Bool)
 (Γ:C→ℝ)(Φ:C×ℝ→C)(i:C)(K:Set (ℝ×Y))(η c m:ℝ):Prop:=
 ∀ε∈Ioo (0:ℝ) η,∀z:E,(axisRead 1 z,chargedGaussianAngleProjection z)∈K→∀slope:ℝ,|slope|≤c→
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ ε
 let G:=restMassActualNativeSpacetimeTensorPull X H.g z
 let σ:ℝ:=if up then 1 else -1
 let h:=fun q:E=>ε*σ*time (X q)+slope*Real.log (ε*axisRead 1 q)
 G.det<0 ∧ c30rTod5ActualClockDualSquare G (chartPartial h z)≤ -m ∧
 ∀v:E,axisRead 0 v=1→axisRead 1 v=0→fderiv ℝ h z v=1

theorem one_finite_family_of_actual_angular_receivers_makes_the_same_positive_scaled_clock_aperture_and_dual_margin_valid_on_every_angle_and_the_entire_original_time_line_inside_a_fixed_ratio_buffer
 {H:ClassificationInput (M:=M) (S:=S)}{C:Type*}[TopologicalSpace C][CompactSpace C][ChartedSpace Y C]
 (j:ℝ→ℝ×C→M)(time:M→ℝ)(up:Bool)(Γ:C→ℝ)(Φ:C×ℝ→C)(width:C→ℝ)(pos:∀k,0<width k)
 (lo hi:ℝ)(localCone:∀i:C,∀B:Set Y,IsCompact B→B⊆Metric.ball (chartAt Y i i) (width i)→
 ∃η>0,∃c>0,∃m>0,TheActualSameNativeExtremeClockHasBothLogarithmicTiltsInsideItsConcaveTimeConeOverThisCompactRadialAndAngularWindow (H:=H) j time up Γ Φ i (Icc lo hi×ˢB) η c m):
 ∃(F:Finset C)(K:C→Set C)(η m:ℝ),0<η ∧ 0<m ∧
 (∀y,∃i∈F,y∈K i) ∧ ∀i∈F,IsCompact (K i) ∧ K i⊆(chartAt Y i).source ∧
 IsCompact ((chartAt Y i) '' K i) ∧ (chartAt Y i) '' K i⊆Metric.ball (chartAt Y i i) (width i) ∧
 TheActualSameNativeExtremeClockHasBothLogarithmicTiltsInsideItsConcaveTimeConeOverThisCompactRadialAndAngularWindow (H:=H) j time up Γ Φ i (Icc lo hi×ˢ((chartAt Y i) '' K i)) η η m:=by
 classical
 let room:=fun i:C=>Metric.ball (chartAt Y i i) (width i)
 let P:=fun (i:C)(B:Set Y)(r m:ℝ)=>TheActualSameNativeExtremeClockHasBothLogarithmicTiltsInsideItsConcaveTimeConeOverThisCompactRadialAndAngularWindow (H:=H) j time up Γ Φ i (Icc lo hi×ˢB) r r m
 have loc(i:C)(B:Set Y)(bc:IsCompact B)(bl:B⊆room i):∃r>0,∃m>0,P i B r m:=by
   obtain ⟨η,hη,c₀,cp,m,mp,safe⟩:=localCone i B bc bl
   refine ⟨min η c₀,lt_min hη cp,m,mp,?_⟩
   intro ε ep z hz slope hs
   exact safe ε ⟨ep.1,ep.2.trans_le (min_le_left _ _)⟩ z hz slope (hs.trans (min_le_right _ _))
 obtain ⟨F,K,t,m,_,tp,mp,_,cover,cells⟩:=
    the_same_compact_angular_body_has_one_finite_real_receiving_cover_one_late_cut_and_joint_bounds_for_the_actual_power_pressure_and_full_first_jet
     (fun i=>chartAt Y i) (mem_chart_source Y) (fun _=>univ) (fun _=>isOpen_univ) (fun _=>mem_univ _) room (fun _=>Metric.isOpen_ball) (fun i=>Metric.mem_ball_self (pos i)) P (fun _ _ _ _=>True) (fun i B h s=>⟨loc i B h s,1,zero_lt_one,1,zero_le_one,trivial⟩)
 refine ⟨F,K,t,m,tp,mp,cover,?_⟩
 intro i hf
 obtain ⟨kb,km,kw,kt,r,n,r',aux,dr,mn,_,_,paid,_⟩:=cells i hf
 refine ⟨kb,fun _ h=>(km h).1,kw,kt,?_⟩
 intro ε ep z hz slope sc
 obtain ⟨det,margin,line⟩:=paid ε ⟨ep.1,ep.2.trans_le dr⟩ z hz slope (sc.trans dr)
 exact ⟨det,margin.trans (neg_le_neg mn),line⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.one_finite_family_of_actual_angular_receivers_makes_the_same_positive_scaled_clock_aperture_and_dual_margin_valid_on_every_angle_and_the_entire_original_time_line_inside_a_fixed_ratio_buffer
