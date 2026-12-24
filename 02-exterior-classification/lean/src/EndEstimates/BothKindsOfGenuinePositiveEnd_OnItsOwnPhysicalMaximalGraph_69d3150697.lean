import C30RTod6BothOriginalPositiveGravityEndWritersSupplyTheFullComparisonReserveAndCentralAngleOfTheSameTrueNormalizedMetric
import C30RTod6TheTruePositiveRindlerFourMetricCreatesItsOwnOpenLorentzAndPositiveClockRoomAroundItsEntireClosedComparisonBox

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

/-- The original material room supplies all ambient hypotheses, with no new
Lorentz/clock/open-box evidence and no extra boundary angle. The remaining input
is just the actual smooth future maximal graph on an open set containing the
positive spatial box and its measured height bound. -/
def c30rTod6TheActualMaximalPositiveEndConsumesOnlyItsRealGraphAndHeight
 (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(O:Opens E)(κ μ ν:ℝ)(y:Ω)(B:ℝ):Prop:=
 let cr:=(2*κ)⁻¹;let R:=1+(2*B+2)/cr
 ∃ca>0,let A:=1+(2*B+2)/ca
 let K:={x:SpaceModel| |c30rTod5FiniteComparisonLog R x|≤R ∧ |x 1|≤A ∧ |x 2|≤A}
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
 let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
 ∃η>0,∃a b c L M₀:ℝ,0≤a ∧ 0≤b ∧ 0≤c ∧ 0<L ∧ 1≤M₀ ∧ ∀ε∈Ioc (0:ℝ) η,
 let G:=c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ ε y
 let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 (∃W:Opens E,Z⊆W ∧ (∀z∈W,f z∈O ∧ X (f z)∈H.outside ∧ 0<axisRead 1 z) ∧
 (∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) W) ∧ ∀z∈W,IsUnit (G z).det ∧ (G z).transpose=G z ∧
 (∃F:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (F u) (F v)) ∧ 0<graphActualClockSquare G φ z) ∧
 (∀z∈Z,C30RLead14OriginalWeightedReserve G φ z a b c L) ∧
 ∀(U:Set SpaceModel)(h:SpaceModel→ℝ)(n:SpaceModel→E),
 let j:=actualGraphTiltedRepackImmersion h
 IsOpen U→K⊆U→ContDiffOn ℝ ∞ h U→ContDiffOn ℝ ∞ n U→(∀x∈K,|h x|≤B)→
 (∀x∈U,chartB G (j x) (n x) (n x)= -1 ∧ (∀r,chartB G (j x) (n x) (fderiv ℝ j x r)=0) ∧
  actualGraphImmersionMaximalGauge G j n x=0 ∧ chartB G (j x) (eAxis 0) (eAxis 0)<0 ∧ chartB G (j x) (n x) (eAxis 0)<0)→
 ∀x:SpaceModel,x 0=1→x 1=0→x 2=0→-chartB G (j x) (n x) (graphActualTemporalObserver G (axisRead 0) (j x))≤M₀

private theorem tod6_only_the_real_maximal_graph_is_needed_in_the_two_sided_original_metric_room
 (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(g:Cov2)(O:Opens E)(κ μ ν:ℝ)(y:Ω)(B:ℝ)
 (kp:0<κ)(mp:0<μ)(np:0<ν)(bp:0≤B)(gs:∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) O)
 (phys:∀q∈O,0<q 0→0<q 1→X q∈H.outside ∧ g q=restMassActualNativeSpacetimeTensorPull X H.g q)
 (old:c30rTod6TheNormalizedTrueFiniteEndHasItsOwnFixedWindowCentralAngle H X O κ μ ν y B):
 c30rTod6TheActualMaximalPositiveEndConsumesOnlyItsRealGraphAndHeight H X O κ μ ν y B:=by
 classical
 let cr:=(2*κ)⁻¹;let R:=1+(2*B+2)/cr
 obtain ⟨ca,cp,η,ep,a,b,c,L,M₀,ap,bp₁,cc,lp,one,run⟩:=old
 let A:=1+(2*B+2)/ca
 let K:={x:SpaceModel| |c30rTod5FiniteComparisonLog R x|≤R ∧ |x 1|≤A ∧ |x 2|≤A}
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
 let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
 have crp:0<cr:=inv_pos.mpr (mul_pos (by norm_num) kp)
 have Rp:0<R:=add_pos zero_lt_one (div_pos (by linarith only [bp]) crp)
 have Ap:0<A:=add_pos zero_lt_one (div_pos (by linarith only [bp]) cp)
 obtain ⟨_,_,_,_,_,_,coordinates,_⟩:=c30rTod5_the_same_smooth_local_maximal_graph_needs_no_height_and_angle_extension_inside_its_actual_positive_ray_box R A Rp Ap
 have fc:ContDiffOn ℝ ∞ φ {z:E|0<axisRead 1 z}:=(c30rTod5_the_true_physical_rectangular_wall_has_its_exact_log_radial_and_two_angular_covector_components B cr ca bp crp cp (eAxis 1) (by simp [axisRead,eAxis])).1
 refine ⟨ca,cp,η,ep,a,b,c,L,M₀,ap,bp₁,cc,lp,one,?_⟩
 intro e he G f
 obtain ⟨raw,mid⟩:=run e he
 have box(z:E)(hz:z∈Z):f z∈O ∧ 0<axisRead 1 z ∧ IsUnit (G z).det ∧ 0<graphActualClockSquare G φ z:=by
  obtain ⟨fo,_,dt,price⟩:=raw z hz
  exact ⟨fo,(Real.exp_pos _).trans_le hz.2.1.1,dt,lp.trans_le price.hL⟩
 obtain ⟨W,zw,events,smooth,laws⟩:=
  c30rTod6_the_genuine_normal_and_angular_zoom_of_the_original_positive_gravity_physical_metric_has_its_own_open_lorentz_and_temporal_domain_around_the_entire_closed_test_box H X g O μ ν κ e y mp np he.1 gs phys Z φ fc box
 refine ⟨⟨W,zw,events,smooth,laws⟩,fun z hz=>(raw z hz).2.2.2,?_⟩
 intro U h n j ou ku hs ns height actual
 let U':Set SpaceModel:=U ∩ j ⁻¹' (W:Set E)
 have jc:ContinuousOn j U:=actualAxisRepack.symm.continuous.comp_continuousOn (hs.continuousOn.prodMk continuousOn_id)
 have ou':IsOpen U':=by
  apply isOpen_iff_mem_nhds.2;intro z hz
  have meets:∀ᶠ q in 𝓝 z,j q∈W:=(jc.continuousAt (ou.mem_nhds hz.1)) (W.isOpen.mem_nhds hz.2)
  exact Filter.Eventually.and (show ∀ᶠ q in 𝓝 z,q∈U from ou.mem_nhds hz.1) meets
 have k':K⊆U':=by
  intro q hq
  exact ⟨ku hq,zw (show j q∈Z from ⟨abs_le.mp (height q hq),(coordinates q).mp hq⟩)⟩
 have inc:U'⊆U:=fun _ hz=>hz.1
 exact mid U' W h n ou' W.isOpen k' (fun z hz=>(events z hz).2.2) smooth
  (fun z hz=>(laws z hz).1) (fun z hz=>(laws z hz).2.1) (fun z hz=>(laws z hz).2.2.1) (fun z hz=>(laws z hz).2.2.2)
  (hs.mono inc) (ns.mono inc) (fun _ hz=>hz.2) height (fun z hz=>actual z hz.1)

theorem c30rTod6_the_original_mixed_positive_end_pays_every_ambient_price_of_its_actual_maximal_slice_angle_from_the_original_fields
 {H:ClassificationInput (M:=M) (S:=S)}{Y:Ω×C→M}{κ:ℝ}{i:C}
 (A:OriginalCountedPhysicalRindlerPatch H Y κ i)(μ ν B:ℝ)(kp:0<κ)(mp:0<μ)(np:0<ν)(bp:0≤B):
 c30rTod6TheActualMaximalPositiveEndConsumesOnlyItsRealGraphAndHeight H A.X A.O κ μ ν (A.θ i) B:=
 tod6_only_the_real_maximal_graph_is_needed_in_the_two_sided_original_metric_room H A.X A.g A.O κ μ ν _ B kp mp np bp
 (fun k j=>(A.smooth k j).1) (fun z hz ha hb=>⟨(A.positive_room z hz ha hb).2.1,(A.positive_room z hz ha hb).2.2.2.1⟩)
 (c30rTod6_each_genuine_mixed_rindler_writer_supplies_the_actual_four_dimensional_weighted_reserve_and_central_angle_without_a_boundary_slope A μ ν B kp mp np bp)

theorem c30rTod6_the_original_ordinary_positive_end_pays_every_ambient_price_of_its_actual_maximal_slice_angle_from_the_same_original_fields
 [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
 {H:ClassificationInput (M:=M) (S:=S)}(J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C)
 (A:ActualNativeGaussianFermiWriter H J κ T i)(μ ν B:ℝ)(kp:0<κ)(mp:0<μ)(np:0<ν)(bp:0≤B):
 c30rTod6TheActualMaximalPositiveEndConsumesOnlyItsRealGraphAndHeight H (actualArmSpacetimeRead J κ i) A.O κ μ ν ((chartAt Ω i) i) B:=
 tod6_only_the_real_maximal_graph_is_needed_in_the_two_sided_original_metric_room H _ A.G A.O κ μ ν _ B kp mp np bp
 (fun k j=>(A.differentiable k j).1) (fun z hz ha hb=>⟨(A.raw z hz ha hb).2.1,(A.raw z hz ha hb).2.2.1⟩)
 (c30rTod6_each_true_ordinary_gaussian_writer_of_either_time_sign_supplies_the_same_material_rindler_metric_reserve_and_central_angle J κ T i A μ ν B kp mp np bp)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_mixed_positive_end_pays_every_ambient_price_of_its_actual_maximal_slice_angle_from_the_original_fields
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_ordinary_positive_end_pays_every_ambient_price_of_its_actual_maximal_slice_angle_from_the_same_original_fields
