import C30RSeatEndsTheTrueOrdinaryAngularGeneratorOnItsSignedRindlerFootHasExactlyTheSignedDerivativeOfItsOwnStationaryFlowInTheActualReceivingAngleR2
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

theorem the_same_two_true_ordinary_angular_charts_transport_both_legs_of_the_native_screen_and_the_exact_original_stationary_velocity_by_their_joint_coordinate_derivative
 (γ:C→Bil)(P:StationaryFlow C)(flow:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×C=>P.eval z.1 z.2))
 (σ:ℝ)(i:C)(m:Ω)(hm:m∈(chartAt Ω i).target):
 let a:=chartAt Ω i;let y:=a.symm m;let b:=chartAt Ω y;let D:=fderiv ℝ (b∘a.symm) m
 (∀v w:Ω,c30rTod5LiteralAngularGramWrittenIn γ a m v w=c30rTod5LiteralAngularGramWrittenIn γ b (b y) (D v) (D w)) ∧
 D (σ • deriv (fun t:ℝ=>a (P.eval t y)) 0)=σ • deriv (fun t:ℝ=>b (P.eval t y)) 0:=by
 intro a y b D
 have ya:y∈a.source:=a.map_target hm
 have yb:y∈b.source:=mem_chart_source _ _
 have ma:a y=m:=a.right_inv hm
 let K:=b∘a.symm
 have ai:ContMDiffAt PC PC ∞ a.symm m:=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (a.open_target.mem_nhds hm)
 have bf:ContMDiffAt PC PC ∞ b y:=(contMDiffOn_chart (I:=PC) (x:=y)).contMDiffAt (b.open_source.mem_nhds yb)
 have bi:ContMDiffAt PC PC ∞ b.symm (b y):=(contMDiffOn_chart_symm (I:=PC) (x:=y)).contMDiffAt (b.open_target.mem_nhds (b.map_source yb))
 have ks:ContMDiffAt PC PC ∞ K m:=bf.comp m ai
 have live:∀ᶠ n in 𝓝 m,a.symm n∈b.source:=ai.continuousAt (b.open_source.mem_nhds yb)
 have sameI:b.symm∘K=ᶠ[𝓝 m] (a.symm:Ω→C):=live.mono (fun n hn=>b.left_inv hn)
 have cols(u:Ω):mfderiv PC PC b.symm (b y) (D u)=mfderiv PC PC a.symm m u:=by
   have eq:=mfderiv_comp_apply (I:=PC) (I':=PC) (I'':=PC) m
     (bi.mdifferentiableAt (by simp)) (ks.mdifferentiableAt (by simp)) u
   rw [sameI.mfderiv_eq,mfderiv_eq_fderiv] at eq
   exact eq.symm
 constructor
 · intro u v
   change γ y (mfderiv PC PC a.symm m u) (mfderiv PC PC a.symm m v)=γ (b.symm (b y)) (mfderiv PC PC b.symm (b y) (D u)) (mfderiv PC PC b.symm (b y) (D v))
   rw [b.left_inv yb]
   exact (congrArg₂ (fun x w:Ω=>γ y x w) (cols u) (cols v)).symm
 · let path:=fun t:ℝ=>P.eval t y
   have flow0:path 0=y:=P.zero y
   have ps:ContMDiff RModel PC ∞ path:=flow.comp (contMDiff_id.prodMk contMDiff_const)
   have af:ContMDiffAt PC PC ∞ a (path 0):=by rw [flow0];exact (contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (a.open_source.mem_nhds ya)
   have cv:ContDiffAt ℝ ∞ (a∘path) 0:=contMDiffAt_iff_contDiffAt.mp (af.comp 0 ps.contMDiffAt)
   have hit:m=(a∘path) 0:=by change m=a (path 0);rw [flow0,ma]
   have der:HasDerivAt (K∘(a∘path)) (D (deriv (a∘path) 0)) 0:=
     ((contMDiffAt_iff_contDiffAt.mp ks).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (cv.differentiableAt (by simp)).hasDerivAt hit
   have locally:∀ᶠ t in 𝓝 (0:ℝ),path t∈a.source:=by
     apply ps.continuous.continuousAt
     rw [flow0];exact a.open_source.mem_nhds ya
   have agree:(b∘path)=ᶠ[𝓝 (0:ℝ)](K∘(a∘path)):=locally.mono (fun t ht=>(congrArg b (a.left_inv ht)).symm)
   rw [map_smul];exact congrArg (σ • ·) ((der.congr_of_eventuallyEq agree).deriv.symm)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_two_true_ordinary_angular_charts_transport_both_legs_of_the_native_screen_and_the_exact_original_stationary_velocity_by_their_joint_coordinate_derivative
