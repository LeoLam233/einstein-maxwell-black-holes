import C30RTod6APositiveRadiusIndependentOfThePhysicalScaleInTheOriginalAngularFootAndOfTheWholeCanonicalParameterPaysTheTrueRindlerRectangularReserve
import C30RTod6EveryCanonicalParameterUsesOneHonestOpenSpacetimeRoomWithTheOriginalLorentzGeometryAndTheSameTemporalWallAtTheTrueFiniteEnd
import C30RTod6BothKindsOfGenuinePositiveEndDischargeEveryAmbientHypothesisOfTheCentralAngleTestOnItsOwnPhysicalMaximalGraph

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford
open TopologicalSpace
open scoped BigOperators Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


theorem c30rTod6_the_actual_original_canonical_rank_one_screen_reconstruction_supplies_positive_axis_data_to_the_entire_moving_angular_window
 (m:Matrix Ix4 Ix4 ℝ)(γ:Bil)(Y:Ω)(l L:ℝ)(hl:0≤l)(Lp:0<L)
 (sy:∀u v,γ u v=γ v u)(po:∀u:Ω,u≠0→0<γ u u)
 (read:∀i j:Ix4,m i j=L*((eAxis i 0*eAxis j 1+eAxis i 1*eAxis j 0)/2+
  (γ (physicalSharpArmAxis (eAxis i)) (physicalSharpArmAxis (eAxis j))-
   (l*(2-l*(-γ Y Y))/(1-l*(-γ Y Y))^2)*γ Y (physicalSharpArmAxis (eAxis i))*γ Y (physicalSharpArmAxis (eAxis j))))):
 c30rTod6EveryActualCanonicalAxisSplitsIntoItsOwnPositiveNormalScaleAndScreen m:=by
 let G:=c30rTod5NativeSharpEndScreen γ Y l
 have rows:=c30rTod5_the_original_positive_screen_pays_its_strict_projective_lower_bound_and_its_actual_symmetry γ sy po Y l hl
 refine ⟨L,L • G,Lp,?_,?_,?_⟩
 · intro u v;change L*G u v=L*G v u;rw [rows.2.1]
 · intro u ne;change 0<L*G u u;exact mul_pos Lp (rows.2.2.2 u ne)
 · intro i j;rw [read]
   dsimp only [physicalSharpArmAxis]
   simp only [G,c30rTod5NativeSharpEndScreen,c30rTod5NativeEndRankCoefficient,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,mul_neg,sub_neg_eq_add]
   ring


/-- Only the *actual* graph, its true future normal, bounded measured height
and true maximal equation enter this conditional endpoint. -/
def c30rTod6TheGivenPositiveRectangularCapBoundsItsActualCentralAngle
 (G:Cov2)(B R A M₀:ℝ):Prop:=
 let K:={x:SpaceModel| |c30rTod5FiniteComparisonLog R x|≤R ∧ |x 1|≤A ∧ |x 2|≤A}
 ∀(U:Set SpaceModel)(h:SpaceModel→ℝ)(n:SpaceModel→E),let j:=actualGraphTiltedRepackImmersion h
 IsOpen U→K⊆U→ContDiffOn ℝ ∞ h U→ContDiffOn ℝ ∞ n U→(∀x∈K,|h x|≤B)→
 (∀x∈U,chartB G (j x) (n x) (n x)= -1 ∧ (∀r,chartB G (j x) (n x) (fderiv ℝ j x r)=0) ∧
  actualGraphImmersionMaximalGauge G j n x=0 ∧ chartB G (j x) (eAxis 0) (eAxis 0)<0 ∧ chartB G (j x) (n x) (eAxis 0)<0)→
 ∀x:SpaceModel,x 0=1→x 1=0→x 2=0→-chartB G (j x) (n x) (graphActualTemporalObserver G (axisRead 0) (j x))≤M₀

/-- Uniformity is over the Cartesian product of the real deformation interval,
the independent positive radius, and a fixed nontrivial angular ball in the
same actual receiving chart. In particular its angular radius does not collapse
with the physical zoom (the useful feature when covering a complete rim). -/
def c30rTod6TheWholeActualFiniteAngularRoomHasOneUniformMaximalGraphAngle
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(O:Opens E)
 (κ μ ν:ℝ)(y:Ω)(K:Set Ω)(B:ℝ):Prop:=
 let cr:=(2*κ)⁻¹;let R:=1+(2*B+2)/cr
 ∃ca>0,let A:=1+(2*B+2)/ca
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
 let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
 ∃d>0,∃a b C L M₀:ℝ,0<R ∧ 0<A ∧ 0≤a ∧ 0≤b ∧ 0≤C ∧ 0<L ∧ 1≤M₀ ∧
 ∀u∈K∩closedBall y d,∀ε∈Ioc (0:ℝ) d,
 c30rTod6FixedOriginalTrueFiniteEndOpenGeometry H Q X g O κ μ ν ε u Z φ ∧
 ∀s∈Icc (0:ℝ) 1,let G:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ ε u
 (∀z∈Z,C30RLead14OriginalWeightedReserve G φ z a b C L) ∧ c30rTod6TheGivenPositiveRectangularCapBoundsItsActualCentralAngle G B R A M₀

private theorem tod6_the_true_family_of_measured_angular_points_receives_their_common_uniform_rectangular_local_graph_comparison
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(O:Opens E)(κ μ ν B:ℝ)(K:Set Ω)(y:Ω)
 (mp:0<μ)(np:0<ν)(kp:0<κ)(bp:0≤B)(center:c30rTod5LiftArmScreen y∈O)
 (sm:∀s∈Icc (0:ℝ) 1,∀x∈O,∀i j:Ix4,ContDiffAt ℝ ∞ (fun q:ℝ×E=>g q.1 q.2 i j) (s,x))
 (split:∀s∈Icc (0:ℝ) 1,c30rTod6EveryActualCanonicalAxisSplitsIntoItsOwnPositiveNormalScaleAndScreen (g s (c30rTod5LiftArmScreen y)))
 (jets:∀Z:Set E,IsCompact Z→(∀z∈Z,0<axisRead 1 z)→c30rTod6UniformActualSharpRindlerJets H Q X g O κ μ ν K Z):
 c30rTod6TheWholeActualFiniteAngularRoomHasOneUniformMaximalGraphAngle H Q X g O κ μ ν y K B:=by
 classical
 obtain ⟨ca,cp,d,dp,a,b,C₀,L,rp,ap,a0,b0,c0,lp,w⟩:=
  c30rTod6_one_reference_screen_on_the_same_real_signed_writer_pays_all_weighted_prices_for_a_whole_open_set_of_angular_centers_independently_of_the_small_physical_scale_and_parameter g O y μ ν κ B mp np kp bp center sm split
 let cr:=(2*κ)⁻¹;let R:=1+(2*B+2)/cr;let A:=1+(2*B+2)/ca
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
 let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
 have Zc:IsCompact Z:=c30rTod5_the_actual_four_dimensional_comparison_box_is_compact_in_the_true_linear_physical_slots B R A
 have crp:0<cr:=inv_pos.mpr (mul_pos (by norm_num) kp)
 have phi:ContDiffOn ℝ ∞ φ {z:E|0<axisRead 1 z}:=(c30rTod5_the_true_physical_rectangular_wall_has_its_exact_log_radial_and_two_angular_covector_components B cr ca bp crp cp (eAxis 1) (by simp [axisRead,eAxis])).1
 obtain ⟨η,ηp,jet⟩:=jets Z Zc (fun z h=>(Real.exp_pos _).trans_le h.2.1.1)
 obtain ⟨_,_,raw⟩:=jet 0
 obtain ⟨M₀,m1,mid⟩:=c30rTod5_the_actual_nondegenerate_rectangular_maximal_graph_pays_its_true_central_time_angle_without_a_boundary_slope B cr ca a b C₀ L bp crp cp a0 b0 c0 lp
 obtain ⟨_,_,_,_,_,_,coordinates,_⟩:=c30rTod5_the_same_smooth_local_maximal_graph_needs_no_height_and_angle_extension_inside_its_actual_positive_ray_box R A rp ap
 refine ⟨ca,cp,min d η,lt_min dp ηp,a,b,C₀,L,M₀,rp,ap,a0,b0,c0,lp,m1,?_⟩
 intro u hu ε he
 let f:=fun z:E=>c30rTod5LiftArmScreen u+ε • actualTwoRatioRindlerShape μ ν κ z
 let U:=f ⁻¹' (O:Set E)∩{z:E|0<axisRead 1 z}
 let G:=fun s=>c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ ε u
 let D:=fun s=>c30rTod5NativePositiveRindlerWeightedZoom (g s) μ ν κ (ε,u)
 have hb:u∈closedBall y d:=closedBall_subset_closedBall (min_le_left _ _) hu.2
 have heD:ε∈Icc (0:ℝ) d:=⟨he.1.le,he.2.trans (min_le_left _ _)⟩
 obtain ⟨uo,zu,domain,tab,_⟩:=raw ε ⟨he.1,he.2.trans (min_le_right _ _)⟩ u hu.1
 have rr(s:ℝ)(hs:s∈Icc (0:ℝ) 1)(z:E)(hz:z∈Z):IsUnit (G s z).det ∧ C30RLead14OriginalWeightedReserve (G s) φ z a b C₀ L:=by
  obtain ⟨_,det,price⟩:=w s hs u hb ε heD z hz
  have real:EqOn (D s) (G s) U:=fun q hh=>(tab s hs hh).symm
  exact ⟨(real (zu hz)) ▸ det,c30rTod5_same_true_ambient_metric_and_comparison_clock_germs_keep_all_weighted_reserve_on_the_retained_open_room (D s) (G s) φ φ U uo real (fun _ _=>rfl) z (zu hz) a b C₀ L price⟩
 have fix:=c30rTod6_each_fixed_actual_canonical_end_box_and_wall_with_positive_costs_for_every_parameter_admit_one_common_open_physical_room H Q X g O κ μ ν ε u Z φ Zc phi sm uo zu domain tab
  (fun s hs z hz=>⟨(rr s hs z hz).1,lp.trans_le (rr s hs z hz).2.hL⟩)
 refine ⟨fix,?_⟩
 obtain ⟨W,zw,ev,withinW⟩:=fix
 intro s hs G₀
 obtain ⟨smooth,_,fr⟩:=withinW s hs
 refine ⟨fun z hz=>(rr s hs z hz).2,?_⟩
 dsimp only [c30rTod6TheGivenPositiveRectangularCapBoundsItsActualCentralAngle]
 intro V h n vo kV hc nc height geo
 let K₀:Set SpaceModel:={x:SpaceModel| |c30rTod5FiniteComparisonLog R x|≤R ∧ |x 1|≤A ∧ |x 2|≤A}
 let j:=actualGraphTiltedRepackImmersion h
 let V':Set SpaceModel:=V∩j ⁻¹' (W:Set E)
 have jc:ContinuousOn j V:=actualAxisRepack.symm.continuous.comp_continuousOn (hc.continuousOn.prodMk continuousOn_id)
 have oo:IsOpen V':=by
  apply isOpen_iff_mem_nhds.2;intro z hz
  have meets:∀ᶠ q in 𝓝 z,j q∈W:=(jc.continuousAt (vo.mem_nhds hz.1)) (W.isOpen.mem_nhds hz.2)
  exact Filter.Eventually.and (show ∀ᶠ q in 𝓝 z,q∈V from vo.mem_nhds hz.1) meets
 have incl:V'⊆V:=fun _ hh=>hh.1
 have sub:K₀⊆V':=by intro x hx;exact ⟨kV hx,zw (show j x∈Z from ⟨abs_le.mp (height x hx),(coordinates x).mp hx⟩)⟩
 exact mid (G s) V' W h n oo W.isOpen sub (fun z hz=>(ev z hz).2.1) smooth
   (fun z hz=>(fr z hz).1) (fun z hz=>(fr z hz).2.1) (fun z hz=>(fr z hz).2.2.1) (fun z hz=>(fr z hz).2.2.2)
   (hc.mono incl) (nc.mono incl) (fun z hz=>hz.2) height (fun z hz=>geo z hz.1) (fun z hz=>(rr s hs z hz).2)

theorem c30rTod6_every_actual_mixed_positive_gravity_end_supports_the_same_central_angle_and_true_spacetime_open_comparison_on_a_whole_independently_moving_angular_neighborhood
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {Y₀:Ω×C→M}{κ:ℝ}{i:C}{A:OriginalCountedPhysicalRindlerPatch H Y₀ κ i}(W:OriginalCountedSignedSharpRindlerRoom Q adm A)
 (μ ν B:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(bp:0≤B):
 c30rTod6TheWholeActualFiniteAngularRoomHasOneUniformMaximalGraphAngle H Q A.X W.g W.O κ μ ν (A.θ i) ((fun x:E=>(x 2,x 3)) '' W.K) B:=by
 let y:=A.θ i
 let p:=c30rTod5LiftArmScreen y
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.g y
 let V:=physicalSharpArmAxis (W.vel p)
 have pk:p∈W.K:=W.cast_foot i W.center
 have pO:p∈W.O:=by simpa only [zero_smul,add_zero] using W.inside p pk 0 ⟨le_rfl,W.pos.le⟩
 have g₀:=c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label H Y₀ κ A
 refine tod6_the_true_family_of_measured_angular_points_receives_their_common_uniform_rectangular_local_graph_comparison H Q A.X W.g W.O κ μ ν B _ y mp np kp bp pO W.signed ?_
  (c30rTod6_the_entire_actual_canonical_family_of_a_mixed_positive_gravity_end_pays_one_common_compact_price_for_every_finite_jet_of_its_true_normalized_metric Q adm W μ ν mp np)
 intro s hs
 obtain ⟨_,_,Lp,read⟩:=W.exact_zero s hs
 have hl:0≤(1-s)/(1+s):=div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
 exact c30rTod6_the_actual_original_canonical_rank_one_screen_reconstruction_supplies_positive_axis_data_to_the_entire_moving_angular_window (W.g s p) γ V ((1-s)/(1+s)) _ hl Lp (g₀.2.1 i A.center) g₀.2.2 read

theorem c30rTod6_every_actual_ordinary_positive_gravity_end_supports_the_same_central_angle_and_true_spacetime_open_comparison_on_a_whole_independently_moving_angular_neighborhood
 [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {J:ℝ→ℝ×C→M}{κ T:ℝ}{i:C}{A:ActualNativeGaussianFermiWriter H J κ T i}(W:OriginalCountedSignedSharpOrdinaryRoom Q adm A)
 (μ ν B:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(bp:0≤B):
 c30rTod6TheWholeActualFiniteAngularRoomHasOneUniformMaximalGraphAngle H Q (actualArmSpacetimeRead J κ i) W.g W.O κ μ ν ((chartAt Ω i) i) ((fun x:E=>(x 2,x 3)) '' W.K) B:=by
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
 refine tod6_the_true_family_of_measured_angular_points_receives_their_common_uniform_rectangular_local_graph_comparison H Q _ W.g W.O κ μ ν B _ y mp np kp bp pO W.signed ?_
  (c30rTod6_the_entire_actual_canonical_family_of_an_ordinary_positive_gravity_end_pays_one_common_compact_price_for_every_finite_jet_of_its_true_normalized_metric Q adm W μ ν mp np)
 intro s hs
 obtain ⟨_,_,Lp,read⟩:=W.exact_zero s hs
 have hl:0≤(1-s)/(1+s):=div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
 exact c30rTod6_the_actual_original_canonical_rank_one_screen_reconstruction_supplies_positive_axis_data_to_the_entire_moving_angular_window (W.g s p) γ V ((1-s)/(1+s)) _ hl Lp sy po read
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_actual_mixed_positive_gravity_end_supports_the_same_central_angle_and_true_spacetime_open_comparison_on_a_whole_independently_moving_angular_neighborhood
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_actual_ordinary_positive_gravity_end_supports_the_same_central_angle_and_true_spacetime_open_comparison_on_a_whole_independently_moving_angular_neighborhood
