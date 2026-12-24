import C30RTod6TheGenuineCanonicalMaximalGraphThroughoutTheFullPositiveGravityAngularRoomPaysItsPhysicalTimeVectorAndClockAndUsesOnlyItsActualFutureNormal

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open TopologicalSpace
open scoped BigOperators Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

private theorem tod6_a_larger_bound_pays_the_same_actual_measured_central_angle
 (G:Cov2)(B R A m m':ℝ)(h:c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle G B R A m)
 (hm:m≤m'):c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle G B R A m':=by
 dsimp only [c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle]
 intro U w n uo incl ws ns height actual x rad x₁ x₂
 exact (h U w n uo incl ws ns height actual x rad x₁ x₂).trans hm

/-- A finite material atlas, not a single global chart. One transverse radius
and one bound work at every angular point of this very rim, including both
endpoints of the original canonical parameter. The rectangular comparison
wall remains the one constructed in each true chart. -/
def c30rTod6ThisActualCompactFiniteGravityEndHasOneUniformCentralSlopePrice
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)
 (θ:C→OpenPartialHomeomorph C Ω)(X:C→E→M)(g:C→ℝ→Cov2)(O:C→Opens E)(near:C→Set C)
 (κ μ ν B:ℝ):Prop:=
 let cr:=(2*κ)⁻¹;let R:=1+(2*B+2)/cr
 ∃I:Finset C,∃V:C→Set C,∃δ>0,∃t>0,∃m≥1,∃ca:C→ℝ,
 (∀i,0<ca i ∧ IsOpen (V i) ∧ i∈V i ∧ V i⊆near i) ∧
 (∀p:C,∃i∈I,p∈V i) ∧
 ∀i∈I,let A:=1+(2*B+2)/(ca i)
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
 let φ:=c30rTod5TrueRectangularLogWallClock cr (ca i) (B+1)
 ∃a b C₀ L:ℝ,0<R ∧ 0<A ∧ 0≤a ∧ 0≤b ∧ 0≤C₀ ∧ 0<L ∧
 ∀p∈V i,∀ε∈Ioc (0:ℝ) δ,let u:=(θ i) p
 c30rTod6FixedOriginalTrueFiniteEndOpenGeometry H Q (X i) (g i) (O i) κ μ ν ε u Z φ ∧
 ∀s∈Icc (0:ℝ) 1,let G:=c30rTod6OriginalPhysicalPositiveZoom (X i) (c30rGlobalSharpTensor Q s) μ ν κ ε u
 (∀z∈Z,(G z 0 0≤ -t ∧ (G z)⁻¹ 0 0≤ -t) ∧ C30RLead14OriginalWeightedReserve G φ z a b C₀ L) ∧
 c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle G B R A m

private theorem tod6_the_whole_marked_angular_body_of_a_single_actual_end_has_one_common_small_radius_and_central_angle
 [CompactSpace C](H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)
 (θ:C→OpenPartialHomeomorph C Ω)(X:C→E→M)(g:C→ℝ→Cov2)(O:C→Opens E)(near:C→Set C)(K:C→Set Ω)
 (κ μ ν B:ℝ)(base:∀i,IsOpen (near i)∧i∈near i∧near i⊆(θ i).source)(foot:∀i p,p∈near i→(θ i) p∈K i)
 (one:∀i,c30rTod6AnActualRindlerTubePaysItsGenuineTimeLineAndEveryFutureMaximalGraphOnTheSameBox H Q (X i) (g i) (O i) κ μ ν ((θ i) i) (K i) B):
 c30rTod6ThisActualCompactFiniteGravityEndHasOneUniformCentralSlopePrice H Q θ X g O near κ μ ν B:=by
 classical
 let cr:=(2*κ)⁻¹;let R:=1+(2*B+2)/cr
 have pointed(i:C):
  ∃ca>0,∃d>0,∃t>0,∃M₀≥1,∃a b C₀ L:ℝ,0<R ∧ 0<1+(2*B+2)/ca ∧ 0≤a ∧ 0≤b ∧ 0≤C₀ ∧ 0<L ∧
  ∀u∈K i∩closedBall ((θ i) i) d,∀ε∈Ioc (0:ℝ) d,
  let z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R (1+(2*B+2)/ca)
  let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
  c30rTod6FixedOriginalTrueFiniteEndOpenGeometry H Q (X i) (g i) (O i) κ μ ν ε u z φ ∧
  ∀s∈Icc (0:ℝ) 1,let G:=c30rTod6OriginalPhysicalPositiveZoom (X i) (c30rGlobalSharpTensor Q s) μ ν κ ε u
  (∀p∈z,(G p 0 0≤ -t ∧ (G p)⁻¹ 0 0≤ -t) ∧ C30RLead14OriginalWeightedReserve G φ p a b C₀ L) ∧
  c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle G B R (1+(2*B+2)/ca) M₀:=one i
 choose ca cp d dp t tp m m1 a b cost L rp ap a0 b0 c0 Lp price using pointed
 let V(i:C):Set C:=near i∩((θ i) ⁻¹' Metric.ball ((θ i) i) (d i))
 have vp(i:C):IsOpen (V i)∧i∈V i∧V i⊆near i:=by
  have qc:ContinuousOn (θ i) (near i):=(θ i).continuousOn.mono (base i).2.2
  exact ⟨qc.isOpen_inter_preimage (base i).1 Metric.isOpen_ball,⟨(base i).2.1,Metric.mem_ball_self (dp i)⟩,inter_subset_left⟩
 obtain ⟨I,cov⟩:=isCompact_univ.elim_finite_subcover V (fun i=>(vp i).1) (fun p _=>mem_iUnion.mpr ⟨p,(vp p).2.1⟩)
 have common(w:C→ℝ)(pos:∀i,0<w i)(T:Finset C):∃δ>0,∀i∈T,δ≤w i:=by
  induction T using Finset.induction_on with
  | empty=>exact ⟨1,zero_lt_one,by simp⟩
  | @insert j T hj ih =>
    obtain ⟨δ,p,hs⟩:=ih
    refine ⟨min δ (w j),lt_min p (pos j),?_⟩
    intro i hi;rcases Finset.mem_insert.mp hi with rfl|hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hs i hi)
 obtain ⟨δ,δp,de⟩:=common d dp I
 obtain ⟨t₀,t₀p,tl⟩:=common t tp I
 let M₁:=1+∑i∈I,m i
 have mn:∀i,0≤m i:=fun i=>zero_le_one.trans (m1 i)
 have mlo:1≤M₁:=le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>mn i))
 have cap(i:C)(hi:i∈I):m i≤M₁:=by
  have z:=Finset.single_le_sum (f:=m) (fun j _=>mn j) hi
  change m i≤1+∑j∈I,m j
  linarith only [z]
 refine ⟨I,V,δ,δp,t₀,t₀p,M₁,mlo,ca,fun i=>⟨cp i,vp i⟩,?_,?_⟩
 · intro p;obtain ⟨i,hi,hp⟩:=mem_iUnion₂.mp (cov (mem_univ p));exact ⟨i,hi,hp⟩
 · intro i hi A Z φ
   refine ⟨a i,b i,cost i,L i,rp i,ap i,a0 i,b0 i,c0 i,Lp i,?_⟩
   intro p hp ε he u
   obtain ⟨phys,family⟩:=price i u ⟨foot i p hp.1,Metric.ball_subset_closedBall hp.2⟩ ε ⟨he.1,he.2.trans (de i hi)⟩
   refine ⟨phys,?_⟩;intro s hs G
   obtain ⟨rr,hh⟩:=family s hs
   exact ⟨fun z hz=>⟨⟨(rr z hz).1.1.trans (neg_le_neg (tl i hi)),(rr z hz).1.2.trans (neg_le_neg (tl i hi))⟩,(rr z hz).2⟩,tod6_a_larger_bound_pays_the_same_actual_measured_central_angle G B R A (m i) M₁ hh (cap i hi)⟩

private theorem tod6_the_true_lift_of_an_angular_foot_reproduces_that_angle_on_projection (p:Ω):
 ((c30rTod5LiftArmScreen p) 2,(c30rTod5LiftArmScreen p) 3)=p:=by
 ext <;> simp [c30rTod5LiftArmScreen,eAxis]

theorem c30rTod6_the_original_mixed_finite_body_has_one_finite_cover_for_all_its_positive_radii_and_all_canonical_metrics_on_its_genuine_graph
 [CompactSpace C]{H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {Y:Ω×C→M}{κ:ℝ}(A:∀i:C,OriginalCountedPhysicalRindlerPatch H Y κ i)(W:∀i:C,OriginalCountedSignedSharpRindlerRoom Q adm (A i))
 (μ ν B:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(bp:0≤B):
 c30rTod6ThisActualCompactFiniteGravityEndHasOneUniformCentralSlopePrice H Q (fun i=>(A i).θ) (fun i=>(A i).X) (fun i=>(W i).g) (fun i=>(W i).O) (fun i=>(W i).near) κ μ ν B:=by
 refine tod6_the_whole_marked_angular_body_of_a_single_actual_end_has_one_common_small_radius_and_central_angle H Q _ _ _ _ _
  (fun i=>(fun x:E=>(x 2,x 3)) '' (W i).K) κ μ ν B (fun i=>⟨(W i).open_near,(W i).center,(W i).chart⟩) ?_
  (fun i=>c30rTod6_the_actual_mixed_positive_gravity_graph_has_uniform_time_lines_dual_clocks_and_interior_angles_with_no_external_timelike_vertical_assumption Q adm (W i) μ ν B mp np kp bp)
 intro i p hp
 exact ⟨c30rTod5LiftArmScreen ((A i).θ p),(W i).cast_foot p hp,tod6_the_true_lift_of_an_angular_foot_reproduces_that_angle_on_projection _⟩

theorem c30rTod6_the_original_ordinary_finite_body_has_one_finite_cover_for_all_its_positive_radii_and_all_canonical_metrics_on_its_genuine_graph
 [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C][CompactSpace C]{H:ClassificationInput (M:=M) (S:=S)}
 (Q:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {J:ℝ→ℝ×C→M}{κ T:ℝ}(A:∀i:C,ActualNativeGaussianFermiWriter H J κ T i)(W:∀i:C,OriginalCountedSignedSharpOrdinaryRoom Q adm (A i))
 (μ ν B:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(bp:0≤B):
 c30rTod6ThisActualCompactFiniteGravityEndHasOneUniformCentralSlopePrice H Q (chartAt Ω) (actualArmSpacetimeRead J κ) (fun i=>(W i).g) (fun i=>(W i).O) (fun i=>(W i).near) κ μ ν B:=by
 refine tod6_the_whole_marked_angular_body_of_a_single_actual_end_has_one_common_small_radius_and_central_angle H Q _ _ _ _ _
  (fun i=>(fun x:E=>(x 2,x 3)) '' (W i).K) κ μ ν B (fun i=>⟨(W i).open_near,(W i).center,(W i).chart⟩) ?_
  (fun i=>c30rTod6_the_actual_ordinary_positive_gravity_graph_has_uniform_time_lines_dual_clocks_and_interior_angles_with_no_external_timelike_vertical_assumption Q adm (W i) μ ν B mp np kp bp)
 intro i p hp
 exact ⟨c30rTod5LiftArmScreen ((chartAt Ω i) p),(W i).cast_foot p hp,tod6_the_true_lift_of_an_angular_foot_reproduces_that_angle_on_projection _⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_mixed_finite_body_has_one_finite_cover_for_all_its_positive_radii_and_all_canonical_metrics_on_its_genuine_graph
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_ordinary_finite_body_has_one_finite_cover_for_all_its_positive_radii_and_all_canonical_metrics_on_its_genuine_graph
