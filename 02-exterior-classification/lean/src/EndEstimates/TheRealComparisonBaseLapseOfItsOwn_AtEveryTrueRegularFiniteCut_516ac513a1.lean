import C30RTod6TheSameRegularMaximalGraphReadsTheLapseOfItsActualBoostThroughItsOwnRaisedConormalAtEveryFiniteComparisonRadius
import C30RTod6TheActualStationaryGeneratorInTheRegularFiniteComparisonCoordinatesIsThePhysicalBoostAndItsOwnAngularAction
import C30RTod6TheTrueBaseMetricUnitNormalOfTheSameFiniteEndGraphReadsExactlyItsSharpGraphLapseTimesItsOwnCubeRoot
namespace EMClassification.C30RSeatEnds
open Set Filter Function Matrix Topology ClassificationInput Tod4 Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic Tod3.Recovery
open scoped BigOperators Matrix Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => ℝ×ℝ
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {H:ClassificationInput (M:=M) (S:=S)}
def c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet (v:Ω):SpaceModel:=
 v.1 • endUnitAxis 1+v.2 • endUnitAxis 2

private theorem tod6_true_boost_at_the_same_graph_is_the_time_minus_height_column
 (w:SpaceModel→ℝ)(p:SpaceModel)(v:Ω)(k:ℝ):
 c30rTod6TrueRegularBoostField k v (actualStationaryGraphWrittenInclusion w p)=
 c30rTod6RegularSpacetimeSlots (k*(p 0)) ((k*w p) • endUnitAxis 0+(1:ℝ) • c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet v):=by
 have h0:actualStationaryGraphWrittenInclusion w p 0=w p:=rfl
 have h1:actualStationaryGraphWrittenInclusion w p 1=p 0:=rfl
 let W:SpaceModel:=(k*w p) • endUnitAxis 0+(1:ℝ) • c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet v
 apply PiLp.ext;intro i;fin_cases i
 · change _=k*(p 0)
   simp [c30rTod6TrueRegularBoostField,eAxis,h0,h1]
 · change _=W 0
   simp [W,c30rTod6TrueRegularBoostField,c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet,eAxis,endUnitAxis,h0,h1]
 · change _=W 1
   simp [W,c30rTod6TrueRegularBoostField,c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet,eAxis,endUnitAxis,h0,h1]
 · change _=W 2
   simp [W,c30rTod6TrueRegularBoostField,c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet,eAxis,endUnitAxis,h0,h1]

/-- On the true positive collar the old original physical time field is
used and the new normal is the actual unit normal of g_b, not an arbitrary
coefficient attached to a coordinate defining function.  The estimate
keeps the rotational derivative, even when the angular Killing vector has
zeros.  It requires only the measured pressure and first Hölder jet of the
same reflected graph. -/
theorem c30rTod6_on_the_true_finite_comparison_cut_the_original_stationary_field_has_a_uniform_Holder_lapse_for_the_actual_unit_normal_of_the_base_metric
 (Q:ActualNormalizedErnstPotentials H)(s μ ν:ℝ)(X:E→M)(P:GraphSlopeField)(w:SpaceModel→ℝ)
 (p a:SpaceModel)(v:Ω)(k ρ B α C D M₀ price p₀:ℝ)(t:ℝ→ℝ)
 (ρp:0≤ρ)(bp:0≤B)(height:|t ρ|≤B)(ep:0<α)(el:α≤1)(cp:0≤C)(dp:0≤D)(mp:0≤M₀)
 (wp:DifferentiableAt ℝ w a)(a0:a 0=0)(trace:∀ᶠ q in 𝓝 a,q 0=0→w q=0)(p0:0<p₀):
 let F:=c30rTod6PhysicalNullRelabel μ ν
 let z:=actualStationaryGraphWrittenInclusion w p
 let y:=X (F z)
 let J:E→L[ℝ]TVec y:=(mfderiv NativeSpaceTimeModel STModel X (F z)).comp F
 let G:=c30rTod6TrueScaledRegularPull μ ν (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Q s))
 let N:=stationaryGraphNormalCoord G P z
 let n:= (c30rGlobalL Q s y)^(-(1/3):ℝ) • (J N)
 let x:=actualGraphFaceRadialCoordinate k t ρ
 let L:=c30rGlobalL Q s y
 let Z:=c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet v
 0<L→L^(1/3:ℝ)≤price→J (c30rTod6TrueRegularBoostField k v z)=H.T y→
 (G z).transpose=G z→IsUnit (G z).det→(∀i,P z i=fderiv ℝ w p (endUnitAxis i))→p₀≤stationaryGraphPressure G P z→
 p 0=x→ x≤1→‖p-a‖=x→|w p|≤M₀*x→|fderiv ℝ w p (endUnitAxis 0)|≤D→‖fderiv ℝ w p-fderiv ℝ w a‖≤C*x^α→
 c30rGlobalBaseTensor Q s y n n= -1 ∧ (∀b:E,chartB G z N b=0→c30rGlobalBaseTensor Q s y n (J b)=0) ∧
 |c30rGlobalBaseTensor Q s y n (H.T y)|≤((price/Real.sqrt p₀)*(|k| * (1+M₀*D)+C*‖Z‖)*(Real.exp (|k| * B))^α)*ρ^α:=by
 intro F z y J G N n x L Z lp cap motion sym det slope pressure radial small distance bound dw holder
 have zeroZ:Z 0=0:=by simp [Z,c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet,endUnitAxis]
 have wall:(fun h:ℝ=>w (a+h • Z))=ᶠ[𝓝 0] fun _:ℝ=>0:=by
  have ct:Continuous (fun h:ℝ=>a+h • Z):=continuous_const.add (continuous_id.smul continuous_const)
  have lim:Tendsto (fun h:ℝ=>a+h • Z) (𝓝 0) (𝓝 a):=by simpa using (ct.continuousAt (x:=(0:ℝ))).tendsto
  filter_upwards [lim.eventually trace] with h hh
  apply hh
  simp [a0,zeroZ]
 let K:=c30rTod6RegularSpacetimeSlots (k*x) ((k*w p) • endUnitAxis 0+(1:ℝ) • Z)
 have foot:c30rTod6TrueRegularBoostField k v z=K:=by
  change c30rTod6TrueRegularBoostField k v (actualStationaryGraphWrittenInclusion w p)=K
  rw [tod6_true_boost_at_the_same_graph_is_the_time_minus_height_column,radial]
 have field:J K=H.T y:=by rw [←foot];exact motion
 obtain ⟨un,orth,base⟩:=c30rTod6_the_actual_positive_regular_chart_of_the_same_sharp_graph_produces_a_true_physical_base_unit_normal_and_exact_stationary_lapse Q s μ ν X z K P lp field sym det (p0.trans_le pressure)
 have trans(i j:Ix4):G z i j=G z j i:=by
  exact (congrFun (congrFun sym j) i)
 have cost:=c30rTod6_the_actual_normal_on_the_same_finite_graph_has_a_uniform_physical_comparison_lapse_price_in_its_own_boost_radius
  G P w p a (endUnitAxis 0) Z k 1 ρ B α C D M₀ L price p₀ t ρp bp height ep el cp dp mp wp wall lp cap p0 trans det slope pressure small distance bound dw holder
 refine ⟨un,orth,?_⟩
 rw [←abs_neg (c30rGlobalBaseTensor Q s y n (H.T y)),base]
 simpa only [abs_one,one_mul] using cost
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_on_the_true_finite_comparison_cut_the_original_stationary_field_has_a_uniform_Holder_lapse_for_the_actual_unit_normal_of_the_base_metric
