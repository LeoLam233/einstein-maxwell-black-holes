import C30RTod6AnEntireAngularNeighborhoodOfTheOriginalOrdinaryOrMixedFiniteEndHasOneAllParameterAngleOnTheGenuineMaximalGraph
import C30RTod6OneUniformStrictTimelikeMarginForBothTheOriginalRindlerTimeVectorAndItsOwnDualClockAtEveryCanonicalParameter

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

/-- The physical normal is future, unit and normal to the *actual*
written maximal graph. Only the physical height and these intrinsic facts
enter: timelikeness of the comparison vertical is not required of the graph. -/
def c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle
 (G:Cov2)(B R A m:ℝ):Prop:=
 let K:={x:SpaceModel| |c30rTod5FiniteComparisonLog R x|≤R ∧ |x 1|≤A ∧ |x 2|≤A}
 ∀(U:Set SpaceModel)(h:SpaceModel→ℝ)(n:SpaceModel→E),let j:=actualGraphTiltedRepackImmersion h
 IsOpen U→K⊆U→ContDiffOn ℝ ∞ h U→ContDiffOn ℝ ∞ n U→(∀x∈K,|h x|≤B)→
 (∀x∈U,chartB G (j x) (n x) (n x)= -1 ∧ (∀r,chartB G (j x) (n x) (fderiv ℝ j x r)=0) ∧
  actualGraphImmersionMaximalGauge G j n x=0 ∧ chartB G (j x) (n x) (eAxis 0)<0)→
 ∀x:SpaceModel,x 0=1→x 1=0→x 2=0→-chartB G (j x) (n x) (graphActualTemporalObserver G (axisRead 0) (j x))≤m

private theorem tod6_the_actual_ambient_time_line_discharges_the_maximal_graphs_vertical_time_assumption
 (G:Cov2)(B R A m:ℝ)(rp:0<R)(ap:0<A)
 (W:Opens E)(zw:c30rTod5ClosedRectangularPhysicalComparisonBox B R A⊆W)(smooth:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G z i j) W)
 (tt:∀z∈c30rTod5ClosedRectangularPhysicalComparisonBox B R A,G z 0 0<0)
 (bound:c30rTod6TheGivenPositiveRectangularCapBoundsItsActualCentralAngle G B R A m):
 c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle G B R A m:=by
 dsimp only [c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle]
 intro U h n uo ck hs ns ht phys
 let j:=actualGraphTiltedRepackImmersion h
 let K:={x:SpaceModel| |c30rTod5FiniteComparisonLog R x|≤R ∧ |x 1|≤A ∧ |x 2|≤A}
 let T:Set E:=(W:Set E)∩(fun z:E=>G z 0 0) ⁻¹' Iio 0
 have top:IsOpen T:=(smooth 0 0).continuousOn.isOpen_inter_preimage W.isOpen isOpen_Iio
 have jc:ContinuousOn j U:=actualAxisRepack.symm.continuous.comp_continuousOn (hs.continuousOn.prodMk continuousOn_id)
 let U':Set SpaceModel:=U∩j ⁻¹' T
 have oc:IsOpen U':=jc.isOpen_inter_preimage uo top
 have incl:U'⊆U:=inter_subset_left
 obtain ⟨_,_,_,_,_,_,coordinates,_⟩:=c30rTod5_the_same_smooth_local_maximal_graph_needs_no_height_and_angle_extension_inside_its_actual_positive_ray_box R A rp ap
 have onBox(x:SpaceModel)(hx:x∈K):j x∈c30rTod5ClosedRectangularPhysicalComparisonBox B R A:=
  ⟨abs_le.mp (ht x hx),(coordinates x).mp hx⟩
 have covers:K⊆U':=fun x hx=>⟨ck hx,zw (onBox x hx),tt _ (onBox x hx)⟩
 apply bound U' h n oc covers (hs.mono incl) (ns.mono incl) ht
 intro x hx
 obtain ⟨unit,ortho,H₀,hand⟩:=phys x hx.1
 have ax:chartB G (j x) (eAxis 0) (eAxis 0)=G (j x) 0 0:=by rw [chartB_eval];simp [eAxis]
 exact ⟨unit,ortho,H₀,by rw [ax];exact hx.2.2,hand⟩

/-- A *single* strictly negative margin is retained for both components
of the very same zoomed original metric, covariant and contravariant. -/
def c30rTod6AnActualRindlerTubePaysItsGenuineTimeLineAndEveryFutureMaximalGraphOnTheSameBox
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(O:Opens E)
 (κ μ ν:ℝ)(y:Ω)(K:Set Ω)(B:ℝ):Prop:=
 let cr:=(2*κ)⁻¹;let R:=1+(2*B+2)/cr
 ∃ca>0,let A:=1+(2*B+2)/ca
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
 let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
 ∃d>0,∃t>0,∃m≥1,∃a b C₀ L:ℝ,0<R ∧ 0<A ∧ 0≤a ∧ 0≤b ∧ 0≤C₀ ∧ 0<L ∧
 ∀u∈K∩closedBall y d,∀ε∈Ioc (0:ℝ) d,
 c30rTod6FixedOriginalTrueFiniteEndOpenGeometry H Q X g O κ μ ν ε u Z φ ∧
 ∀s∈Icc (0:ℝ) 1,let G:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ ε u
 (∀z∈Z,(G z 0 0≤ -t ∧ (G z)⁻¹ 0 0≤ -t) ∧ C30RLead14OriginalWeightedReserve G φ z a b C₀ L) ∧
 c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle G B R A m

private theorem tod6_the_true_axis_margin_enhances_the_same_canonical_Rindler_graph_on_a_whole_independent_angular_room
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(O:Opens E)(κ μ ν B:ℝ)(K:Set Ω)(y:Ω)
 (mp:0<μ)(np:0<ν)(kp:0<κ)(center:c30rTod5LiftArmScreen y∈O)
 (sm:∀s∈Icc (0:ℝ) 1,∀x∈O,∀i j:Ix4,ContDiffAt ℝ ∞ (fun q:ℝ×E=>g q.1 q.2 i j) (s,x))
 (split:∀s∈Icc (0:ℝ) 1,c30rTod6EveryActualCanonicalAxisSplitsIntoItsOwnPositiveNormalScaleAndScreen (g s (c30rTod5LiftArmScreen y)))
 (old:c30rTod6TheWholeActualFiniteAngularRoomHasOneUniformMaximalGraphAngle H Q X g O κ μ ν y K B):
 c30rTod6AnActualRindlerTubePaysItsGenuineTimeLineAndEveryFutureMaximalGraphOnTheSameBox H Q X g O κ μ ν y K B:=by
 obtain ⟨ca,cp,d,dp,a,b,C₀,L,m,rp,ap,a0,b0,c0,lp,m1,price⟩:=old
 let cr:=(2*κ)⁻¹;let R:=1+(2*B+2)/cr;let A:=1+(2*B+2)/ca
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
 let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
 have zc:IsCompact Z:=c30rTod5_the_actual_four_dimensional_comparison_box_is_compact_in_the_true_linear_physical_slots B R A
 obtain ⟨η,ep,t,tp,tt⟩:=c30rTod6_the_original_signed_Rindler_zoom_pays_a_uniform_strict_price_for_both_its_time_line_and_its_time_covector
  g O y μ ν κ mp np kp center sm split Z zc (fun z h=>(Real.exp_pos _).trans_le h.2.1.1)
 refine ⟨ca,cp,min d η,lt_min dp ep,t,tp,m,m1,a,b,C₀,L,rp,ap,a0,b0,c0,lp,?_⟩
 intro u hu ε he
 have hu':u∈K∩closedBall y d:=⟨hu.1,closedBall_subset_closedBall (min_le_left _ _) hu.2⟩
 have huη:u∈closedBall y η:=closedBall_subset_closedBall (min_le_right _ _) hu.2
 obtain ⟨fix,actual⟩:=price u hu' ε ⟨he.1,he.2.trans (min_le_left _ _)⟩
 refine ⟨fix,?_⟩
 obtain ⟨W,zw,_,geometry⟩:=fix
 intro s hs G
 obtain ⟨smG,eq,_⟩:=geometry s hs
 obtain ⟨cost,angle⟩:=actual s hs
 have both(z:E)(hz:z∈Z):G z 0 0≤ -t ∧ (G z)⁻¹ 0 0≤ -t:=by
  have same:G z=c30rTod5NativePositiveRindlerWeightedZoom (g s) μ ν κ (ε,u) z:=eq (zw hz)
  rw [same]
  exact (tt u huη ε ⟨he.1.le,he.2.trans (min_le_right _ _)⟩ s hs z hz).2
 exact ⟨fun z hz=>⟨both z hz,cost z hz⟩,tod6_the_actual_ambient_time_line_discharges_the_maximal_graphs_vertical_time_assumption
  G B R A m rp ap W zw smG (fun z hz=>(both z hz).1.trans_lt (neg_neg_of_pos tp)) angle⟩

theorem c30rTod6_the_actual_mixed_positive_gravity_graph_has_uniform_time_lines_dual_clocks_and_interior_angles_with_no_external_timelike_vertical_assumption
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {Y₀:Ω×C→M}{κ:ℝ}{i:C}{A:OriginalCountedPhysicalRindlerPatch H Y₀ κ i}(W:OriginalCountedSignedSharpRindlerRoom Q adm A)
 (μ ν B:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(bp:0≤B):
 c30rTod6AnActualRindlerTubePaysItsGenuineTimeLineAndEveryFutureMaximalGraphOnTheSameBox H Q A.X W.g W.O κ μ ν (A.θ i) ((fun x:E=>(x 2,x 3)) '' W.K) B:=by
 let y:=A.θ i
 let p:=c30rTod5LiftArmScreen y
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.g y
 let V:=physicalSharpArmAxis (W.vel p)
 have pk:p∈W.K:=W.cast_foot i W.center
 have pO:p∈W.O:=by simpa only [zero_smul,add_zero] using W.inside p pk 0 ⟨le_rfl,W.pos.le⟩
 have g₀:=c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label H Y₀ κ A
 refine tod6_the_true_axis_margin_enhances_the_same_canonical_Rindler_graph_on_a_whole_independent_angular_room H Q A.X W.g W.O κ μ ν B _ y mp np kp pO W.signed ?_
  (c30rTod6_every_actual_mixed_positive_gravity_end_supports_the_same_central_angle_and_true_spacetime_open_comparison_on_a_whole_independently_moving_angular_neighborhood Q adm W μ ν B mp np kp bp)
 intro s hs
 obtain ⟨_,_,Lp,read⟩:=W.exact_zero s hs
 have hl:0≤(1-s)/(1+s):=div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
 exact c30rTod6_the_actual_original_canonical_rank_one_screen_reconstruction_supplies_positive_axis_data_to_the_entire_moving_angular_window (W.g s p) γ V ((1-s)/(1+s)) _ hl Lp (g₀.2.1 i A.center) g₀.2.2 read

theorem c30rTod6_the_actual_ordinary_positive_gravity_graph_has_uniform_time_lines_dual_clocks_and_interior_angles_with_no_external_timelike_vertical_assumption
 [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {J:ℝ→ℝ×C→M}{κ T:ℝ}{i:C}{A:ActualNativeGaussianFermiWriter H J κ T i}(W:OriginalCountedSignedSharpOrdinaryRoom Q adm A)
 (μ ν B:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(bp:0≤B):
 c30rTod6AnActualRindlerTubePaysItsGenuineTimeLineAndEveryFutureMaximalGraphOnTheSameBox H Q (actualArmSpacetimeRead J κ i) W.g W.O κ μ ν ((chartAt Ω i) i) ((fun x:E=>(x 2,x 3)) '' W.K) B:=by
 let y:=(chartAt Ω i) i
 let p:=c30rTod5LiftArmScreen y
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.G y
 let V:=physicalSharpArmAxis (W.vel p)
 have pk:p∈W.K:=W.cast_foot i W.center
 have pO:p∈W.O:=by simpa only [zero_smul,add_zero] using W.inside p pk 0 ⟨le_rfl,W.pos.le⟩
 obtain ⟨_,_,_,_,_,_,sym⟩:=A.form
 have sy(a b:Ω):γ a b=γ b a:=by
  change chartB A.G p (c30rTod5LiftArmScreen a) (c30rTod5LiftArmScreen b)=chartB A.G p (c30rTod5LiftArmScreen b) (c30rTod5LiftArmScreen a)
  rw [chartB_eval,chartB_eval,Finset.sum_comm]
  congr 1;funext j;apply Finset.sum_congr rfl;intro k _;rw [sym p k j,mul_comm ((c30rTod5LiftArmScreen a) k) ((c30rTod5LiftArmScreen b) j)]
 have po:=(c30rTod5_the_missing_vertex_of_the_actual_native_arm_has_a_strict_positive_screen_and_the_same_split_null_block H J κ T i A).1
 refine tod6_the_true_axis_margin_enhances_the_same_canonical_Rindler_graph_on_a_whole_independent_angular_room H Q _ W.g W.O κ μ ν B _ y mp np kp pO W.signed ?_
  (c30rTod6_every_actual_ordinary_positive_gravity_end_supports_the_same_central_angle_and_true_spacetime_open_comparison_on_a_whole_independently_moving_angular_neighborhood Q adm W μ ν B mp np kp bp)
 intro s hs
 obtain ⟨_,_,Lp,read⟩:=W.exact_zero s hs
 have hl:0≤(1-s)/(1+s):=div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
 exact c30rTod6_the_actual_original_canonical_rank_one_screen_reconstruction_supplies_positive_axis_data_to_the_entire_moving_angular_window (W.g s p) γ V ((1-s)/(1+s)) _ hl Lp sy po read
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_mixed_positive_gravity_graph_has_uniform_time_lines_dual_clocks_and_interior_angles_with_no_external_timelike_vertical_assumption
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_ordinary_positive_gravity_graph_has_uniform_time_lines_dual_clocks_and_interior_angles_with_no_external_timelike_vertical_assumption
