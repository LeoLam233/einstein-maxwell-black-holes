import C30RTod6TheSameOriginalRecedingMaximalFillingsOnAllLatePhysicalCutsProduceAnActualMeasuredAnnulusForThePositiveHalfGlobalLimit
import Mathlib.Topology.Compactness.Lindelof
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford
open TopologicalSpace
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C]


private theorem aPositiveOpenPhysicalRoomHasACountableFamilyOfInternallyBufferedBalls
 (D:Opens V)(nd:(D:Set V).Nonempty):
 ∃(z:ℕ→V)(r:ℕ→ℝ),(∀j,0<r j ∧ closedBall (z j) (2*r j) ⊆ (D:Set V)) ∧ (⋃j,ball (z j) (r j))=(D:Set V):=by
 classical
 letI:Nonempty ↥D:=by obtain ⟨x,hx⟩:=nd;exact ⟨⟨x,hx⟩⟩
 have loc(y:↥D):∃r:ℝ,0<r ∧ closedBall y.val (2*r)⊆(D:Set V):=by
   obtain ⟨a,ap,small⟩:=Metric.mem_nhds_iff.mp (D.isOpen.mem_nhds y.property)
   refine ⟨a/3,by linarith only [ap],?_⟩
   intro x hx
   apply small
   exact (Metric.mem_closedBall.mp hx).trans_lt (by linarith only [ap])
 choose r hr small using loc
 let U:↥D→Set V:=fun y=>ball y.val (r y)
 have tot:(D:Set V)⊆⋃y,U y:=fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩
 obtain ⟨ι,cover⟩:=(HereditarilyLindelofSpace.isLindelof (D:Set V)).indexed_countable_subcover U (fun _=>isOpen_ball) tot
 refine ⟨fun j=>(ι j).val,fun j=>r (ι j),fun j=>⟨hr _,small _⟩,Subset.antisymm ?_ cover⟩
 intro x hx
 obtain ⟨j,hx⟩:=mem_iUnion.mp hx
 apply small (ι j)
 exact (Metric.mem_ball.mp hx).le.trans (by linarith only [hr (ι j)])

/-- A compact physical cap can include the missing endpoint: its interior
positive punctured room needs only one scale, one actual filling family,
one closed comparison support and one subsequence. The first usable index
may vary by buffered subannulus. The limit is claimed on that actual
punctured room, not at the unfilled face. -/
theorem c30rTod6_a_single_actual_receding_family_in_the_genuine_positive_collar_selects_one_smooth_maximal_limit_in_its_original_physical_metric_on_the_entire_open_punctured_window_and_all_moving_points_with_one_subsequence
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)
 (θ:C→OpenPartialHomeomorph C Ω)(X:C→E→M)(g:C→ℝ→Cov2)(O:C→Opens E)(near:C→Set C)
 (κ μ ν B:ℝ)(Bnon:0≤B)(source:∀i,near i⊆(θ i).source)
 (book:c30rTod6ThisActualCompactFiniteGravityEndHasOneUniformCentralSlopePrice H Q θ X g O near κ μ ν B):
 ∀p₀:C,∃i:C,p₀∈near i ∧ ∀Kcap:Set V,IsCompact Kcap→∃S₀:Set V,IsCompact S₀ ∧
 (∃R A:ℝ,0<R ∧ 0<A ∧ S₀=(fun q:V×V=>c30rTod6TrueRindlerSpatialRecenter (q.1 0) (q.1 1,q.1 2) q.2) ''
 (Kcap ×ˢ {y:V| |c30rTod5FiniteComparisonLog R y|≤R ∧ |y 1|≤A ∧ |y 2|≤A})) ∧
 ∃ε₀>0,∀ε∈Ioc (0:ℝ) ε₀,

 ∀D:Opens V,(D:Set V).Nonempty→(D:Set V)⊆Kcap→(∀x∈D,0<x 0)→
 let G:=fun a=>c30rTod6OriginalPhysicalPositiveZoom (X i) (c30rGlobalSharpTensor Q a) μ ν κ ε ((θ i) p₀)
 ∀(δ:ℝ)(s:ℕ→ℝ)(u:ℕ→V→ℝ)(F:C30RTod6OriginalUncutPhysicalFillingGeometry G s u),
 (∀n,s n∈Icc δ 1)→0≤δ→
 (∀v∈Icc δ 1,∀x∈D,∀t:ℝ,|t|≤B→(v,actualAxisRepack.symm (t,x))∈F.space)→
 ∀(wall:ℕ→ℝ),Tendsto wall atTop (𝓝 0)→
 (∀n,∀q∈S₀,0<q 0→wall n<ε*(q 0)→q∈F.uncut n)→(∀n,∀q∈S₀,0<q 0→q∈F.uncut n→|u n q|≤B)→
 ∃(d:ℕ→ℕ)(s₀:ℝ)(w:V→ℝ),StrictMono d ∧ s₀∈Icc δ 1 ∧ Tendsto (fun n=>s (d n)) atTop (𝓝 s₀) ∧
 ContDiffOn ℝ ∞ w D ∧ (∀y∈D,Tendsto (fun n=>actualGraphFullJetDisplay (u (d n)) y) atTop (𝓝 (actualGraphFullJetDisplay w y))) ∧
 (∀y∈D,c30rTod6SameFinitePhysicalMaximalEquation G s₀ w y) ∧
 ∀(K:Set V),IsCompact K→K⊆D→∀(x:ℕ→V),(∀n,x n∈K)→
   ∃(b:ℕ→ℕ)(p:V),StrictMono b ∧ p∈K ∧ Tendsto (fun n=>x (b n)) atTop (𝓝 p) ∧
   Tendsto (fun n=>actualAxisRepack.symm (u (d (b n)) (x (b n)),x (b n))) atTop (𝓝 (actualAxisRepack.symm (w p,p))) ∧
   ∀i:Ix3,Tendsto (fun n=>actualGraphVerticalPhysicalSlope (u (d (b n))) (actualAxisRepack.symm (u (d (b n)) (x (b n)),x (b n))) i) atTop
    (𝓝 (actualGraphVerticalPhysicalSlope w (actualAxisRepack.symm (w p,p)) i)):=by
 classical
 intro p₀
 obtain ⟨i,pi,forCap⟩:=c30rTod6_the_actual_original_finite_end_atlas_and_just_the_one_receding_family_of_geometric_maximal_fillings_produce_their_measured_full_annulus_including_its_clock_floor_and_all_buffered_normal_angles H Q θ X g O near κ μ ν B Bnon source book p₀
 refine ⟨i,pi,?_⟩
 intro Kcap kc
 obtain ⟨S₀,cs,exactSupport,h,hp,produce⟩:=forCap Kcap kc
 refine ⟨S₀,cs,exactSupport,h,hp,?_⟩
 intro ε he D nd cap pos G δ s u F sp dp room wall tends uncut bound
 obtain ⟨z,r,windows,cov⟩:=aPositiveOpenPhysicalRoomHasACountableFamilyOfInternallyBufferedBalls D nd
 have one(j:ℕ):∃a:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u,
     a.z=z j ∧ a.R=r j ∧ a.H=B:=
   produce ε he (z j) (r j) (windows j).1 ((windows j).2.trans cap)
      (fun x hx=>pos x ((windows j).2 hx)) δ s u F sp dp
      (fun v hv x hx=>room v hv x ((windows j).2 hx)) wall tends uncut bound
 choose a hz hr _ using one
 have sourceCover:(⋃j:ℕ,ball (a j).z (a j).R)=(D:Set V):=by
   simpa only [hz,hr] using cov
 exact c30rTod6_the_original_receding_finite_maximal_fillings_and_their_true_time_angles_alone_determine_the_smooth_punctured_comparison_at_one_parameter_on_all_moving_cuts G δ s sp u a D sourceCover

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_a_single_actual_receding_family_in_the_genuine_positive_collar_selects_one_smooth_maximal_limit_in_its_original_physical_metric_on_the_entire_open_punctured_window_and_all_moving_points_with_one_subsequence
