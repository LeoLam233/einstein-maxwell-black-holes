import C30RSeatEndsTheTwoActualOrdinaryGaussianReceivingRoomsReadTheirOneOriginalCanonicalFourTensorOnTheirSharedPositiveWedgeAndAtItsSignedAxisR2
import C30RSeatEndsTheInstalledParameterizedCapOnEveryTrueMixedSignedDoubleIsTheCanonicalMovingAngularRindlerLimitUsingItsOwnPhysicalScreenAndTheThreeLiteralErnstTracesR3
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V" => (ℝ×ℝ×Ω)
local notation "C₄" => c30rTod5CanonicalTravelSlots
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]


local notation "PC" => 𝓘(ℝ,Ω)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
variable [IsManifold PC ∞ C]

theorem the_genuine_original_ordinary_stationary_Killing_generator_has_exactly_its_signed_angular_velocity_at_the_true_foot_of_the_unchanged_Gaussian_Rindler_reader
 (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(up:Bool)(κ:ℝ)(kp:κ≠0)(P:StationaryFlow C)
 (flow:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P.eval z.1 z.2))(i:C):
 let σ:=orientedStationaryTime up 1
 let θ:=chartAt Ω i
 let B:=originalSignedAngularBoostInTheTrueMaterialPlane up κ (fun z:ℝ×C=>P.eval z.1 z.2) i
 let x:=nativeArmOriginalCenter i
 physicalSharpArmAxis (genuineMaterialActionGenerator B x)=σ • deriv (fun t:ℝ=>θ (P.eval t i)) 0:=by
 intro σ θ B x
 let t:=fun q:ℝ=>(q,x)
 have axis:((x 2,x 3):Ω)=θ i:=by ext <;>simp [x,θ,nativeArmOriginalCenter,eAxis]
 have hx:(x 2,x 3)∈θ.target:=axis.symm ▸ θ.map_source (mem_chart_source Ω i)
 have d:= (the_two_real_normal_axes_and_the_actual_angular_motion_give_a_smooth_stationary_action_on_the_whole_signed_arm_room_and_the_identical_original_flow_on_its_positive_part H J up κ kp _ flow P.zero i x hx).1.differentiableAt (by simp)
 have t':HasDerivAt t ((1:ℝ),(0:E)) 0:=(hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x)
 have r:HasDerivAt (B∘t) (genuineMaterialActionGenerator B x) 0:=d.hasFDerivAt.comp_hasDerivAt 0 t'
 let π:E→L[ℝ]Ω:=(axisRead 2).prod (axisRead 3)
 have g':HasDerivAt (π∘(B∘t)) (physicalSharpArmAxis (genuineMaterialActionGenerator B x)) 0:=π.hasFDerivAt.comp_hasDerivAt 0 r
 have expr:(π∘(B∘t))=(fun t:ℝ=>θ (P.eval (σ*t) i)):=by
   funext v
   change (physicalSharpArmAxis (nativeArmNormalCoord i ((Real.exp (κ*(orientedStationaryTime up v))*(x 0),Real.exp (-(κ*(orientedStationaryTime up v)))*(x 1)),P.eval (orientedStationaryTime up v) (θ.symm (x 2,x 3)))))=_
   rw [axis,θ.left_inv (mem_chart_source Ω i)]
   have st:orientedStationaryTime up v=σ*v:=by cases up <;>simp [σ,orientedStationaryTime]
   rw [st]
   exact (nativeArmNormalCoord_values i _).2.2
 have at₀:P.eval 0 i=i:=P.zero _
 let p:=fun s:ℝ=>P.eval s i
 have pf:ContMDiff RModel PC ∞ p:=flow.comp (contMDiff_id.prodMk contMDiff_const)
 have live:p 0∈θ.source:=by change P.eval 0 i∈θ.source;rw [at₀];exact mem_chart_source Ω i
 have tf:ContMDiffAt PC PC ∞ θ (p 0):=(contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (θ.open_source.mem_nhds live)
 have v:ContDiffAt ℝ ∞ (fun s:ℝ=>θ (P.eval s i)) 0:=contMDiffAt_iff_contDiffAt.mp (tf.comp 0 pf.contMDiffAt)
 have v':HasDerivAt (fun s:ℝ=>θ (P.eval s i)) (deriv (fun s:ℝ=>θ (P.eval s i)) 0) (σ*0):=by simpa only [mul_zero] using (v.differentiableAt (by simp)).hasDerivAt
 have m:HasDerivAt (fun t:ℝ=>σ*t) σ 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_mul σ
 rw [expr] at g'
 exact g'.unique (v'.scomp 0 m)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_original_ordinary_stationary_Killing_generator_has_exactly_its_signed_angular_velocity_at_the_true_foot_of_the_unchanged_Gaussian_Rindler_reader
