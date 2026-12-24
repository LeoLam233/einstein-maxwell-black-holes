import C30RTod6OneFiniteAtlasControlsTheActualGraphInEveryAngularRoomOfTheEntirePositiveGravityRimInTheOriginalCanonicalMetricFamily

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "Ω"=>(ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold CutModel ∞ S][TopologicalSpace C]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

/-- A genuine open angular disk of a *prescribed* receiving spacetime writer:
all its measured filling caps use the original X and g, even at a centre which was not
among the members of a previously chosen finite subcover. -/
def c30rTod6OneGenuineSelectedEndChartHasItsOwnCenteredPhysicalObserverBook
 (Q:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(O:Opens E)(κ μ ν B:ℝ)(y:Ω):Prop:=
 ∃(D:Opens Ω)(c:y∈D),let e:=D.openPartialHomeomorphSubtypeCoe (show Nonempty ↥D from ⟨⟨y,c⟩⟩)
 c30rTod6ThisActualCompactFiniteGravityEndHasOneUniformCentralSlopePrice H Q (fun _:↥D=>e) (fun _=>X)
  (fun _=>g) (fun _=>O) (fun _=>Set.univ) κ μ ν B

private theorem keepTheActualSelectedPhysicalRoomHX
 (Q:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(O:Opens E)(κ μ ν B:ℝ)(y:Ω)(K:Set Ω)
 (nb:K∈𝓝 y)(one:c30rTod6AnActualRindlerTubePaysItsGenuineTimeLineAndEveryFutureMaximalGraphOnTheSameBox H Q X g O κ μ ν y K B):
 c30rTod6OneGenuineSelectedEndChartHasItsOwnCenteredPhysicalObserverBook Q X g O κ μ ν B y:=by
 classical
 obtain ⟨radius,radpos,inside⟩:=Metric.mem_nhds_iff.mp nb
 obtain ⟨ca,cp,d,dp,t,tp,m,mp,a,b,C₀,L,rp,ap,an,bn,cn,lp,price⟩:=one
 let D:Opens Ω:=⟨ball y (min d radius),isOpen_ball⟩
 have cy:y∈D:=mem_ball_self (lt_min dp radpos)
 let c:↥D:=⟨y,cy⟩
 refine ⟨D,cy,?_⟩
 intro e
 refine ⟨{c},fun _=>Set.univ,d,dp,t,tp,m,mp,fun _=>ca,fun _=>⟨cp,isOpen_univ,mem_univ _,Subset.rfl⟩,fun q=>⟨c,Finset.mem_singleton_self _,mem_univ _⟩,?_⟩
 intro i _ A Z φ
 refine ⟨a,b,C₀,L,rp,ap,an,bn,cn,lp,?_⟩
 intro p _ ε he u
 have up:dist (p.val) y<min d radius:=mem_ball.mp p.property
 have hk:p.val∈K:=inside (mem_ball.mpr (up.trans_le (min_le_right _ _)))
 have hd:p.val∈closedBall y d:=mem_closedBall.mpr (up.le.trans (min_le_left _ _))
 exact price p.val ⟨hk,hd⟩ ε he

private theorem theAnglesContainingAGenuineFootAreANeighbourhoodHX
 (e:OpenPartialHomeomorph C Ω)(p:C)(V:Set C)(op:IsOpen V)(vp:p∈V)(vs:V⊆e.source)
 (K:Set E)(legs:∀u∈V,c30rTod5LiftArmScreen (e u)∈K):
 ((fun z:E=>(z 2,z 3)) '' K)∈𝓝 (e p):=by
 have openImage:IsOpen (e '' V):=e.isOpen_image_of_subset_source op vs
 apply Filter.mem_of_superset (openImage.mem_nhds (mem_image_of_mem e vp))
 rintro _ ⟨q,hq,rfl⟩
 refine ⟨c30rTod5LiftArmScreen (e q),legs q hq,?_⟩
 ext <;> simp [c30rTod5LiftArmScreen,eAxis]

theorem c30rTod6_every_prescribed_genuine_ordinary_Gaussian_receiver_gives_its_own_open_material_disk_the_original_filling_angle_estimates_in_its_own_signed_spacetime_writer
 [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C](Q:ActualNormalizedErnstPotentials H)(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {J:ℝ→ℝ×C→M}{κ T:ℝ}{i:C}{A:ActualNativeGaussianFermiWriter H J κ T i}
 (W:OriginalCountedSignedSharpOrdinaryRoom Q adm A)(μ ν B:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(bp:0≤B):
 c30rTod6OneGenuineSelectedEndChartHasItsOwnCenteredPhysicalObserverBook Q (actualArmSpacetimeRead J κ i) W.g W.O κ μ ν B ((chartAt Ω i) i):=by
 apply keepTheActualSelectedPhysicalRoomHX _ _ _ _ _ _ _ _ _ ((fun z:E=>(z 2,z 3)) '' W.K)
 · exact theAnglesContainingAGenuineFootAreANeighbourhoodHX _ i W.near W.open_near W.center W.chart W.K W.cast_foot
 · exact c30rTod6_the_actual_ordinary_positive_gravity_graph_has_uniform_time_lines_dual_clocks_and_interior_angles_with_no_external_timelike_vertical_assumption Q adm W μ ν B mp np kp bp

theorem c30rTod6_every_prescribed_genuine_attained_or_missing_corner_receiver_gives_its_own_open_material_disk_the_original_filling_angle_estimates_in_its_own_signed_spacetime_writer
 (Q:ActualNormalizedErnstPotentials H)(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {Y:Ω×C→M}{κ:ℝ}{i:C}{A:OriginalCountedPhysicalRindlerPatch H Y κ i}
 (W:OriginalCountedSignedSharpRindlerRoom Q adm A)(μ ν B:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(bp:0≤B):
 c30rTod6OneGenuineSelectedEndChartHasItsOwnCenteredPhysicalObserverBook Q A.X W.g W.O κ μ ν B (A.θ i):=by
 apply keepTheActualSelectedPhysicalRoomHX _ _ _ _ _ _ _ _ _ ((fun z:E=>(z 2,z 3)) '' W.K)
 · exact theAnglesContainingAGenuineFootAreANeighbourhoodHX _ i W.near W.open_near W.center W.chart W.K W.cast_foot
 · exact c30rTod6_the_actual_mixed_positive_gravity_graph_has_uniform_time_lines_dual_clocks_and_interior_angles_with_no_external_timelike_vertical_assumption Q adm W μ ν B mp np kp bp
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_prescribed_genuine_ordinary_Gaussian_receiver_gives_its_own_open_material_disk_the_original_filling_angle_estimates_in_its_own_signed_spacetime_writer
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_prescribed_genuine_attained_or_missing_corner_receiver_gives_its_own_open_material_disk_the_original_filling_angle_estimates_in_its_own_signed_spacetime_writer
