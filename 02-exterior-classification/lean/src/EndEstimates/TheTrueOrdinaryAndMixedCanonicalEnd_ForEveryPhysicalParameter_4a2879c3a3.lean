import C30RTod6OneUniformRectangularAngleReserveAcrossTheWholeClosedParameterIntervalOfTheSameGenuineSignedPositiveEnd
import C30RTod6TheWholeParameterIntervalOfTheActualCanonicalSpacetimeMetricPaysOneOriginalCompactRindlerJetPriceOnOrdinaryAndMixedEnds
import C30RTod6BothOriginalPositiveGravityEndWritersSupplyTheFullComparisonReserveAndCentralAngleOfTheSameTrueNormalizedMetric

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

/-- The Ernst rank-one screen remains positive on its own real tangent plane.
Use the actual normal scale and not an interpolated screen or a new chart. -/
private theorem c30r_the_sharp_axis_of_the_original_Q_has_its_own_true_positive_screen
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

/-- A single choice of comparison walls and one set of true weighted constants
for the actual pullback of g♯_s on a genuine marked finite end, simultaneously in
every scale and every physical parameter. The open equality is with the *same*
signed material writer, and the true positive events land in the original DOC. -/
def c30rTod6TrueCanonicalFamilyHasItsFixedPhysicalWeightedEndBox
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(O:Opens E)(κ μ ν:ℝ)(y:Ω)(B:ℝ):Prop:=
 let cr:=(2*κ)⁻¹
 let R:=1+(2*B+2)/cr
 ∃ca>0,let A:=1+(2*B+2)/ca
 ∃d>0,∃a b C L:ℝ,0<R ∧ 0<A ∧ 0≤a ∧ 0≤b ∧ 0≤C ∧ 0<L ∧
 let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
 ∀ε∈Ioc (0:ℝ) d,
 let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 let U:=f ⁻¹' (O:Set E)∩{z:E|0<axisRead 1 z}
 IsOpen U ∧ c30rTod5ClosedRectangularPhysicalComparisonBox B R A⊆U ∧
 (∀z∈U,X (f z)∈H.outside) ∧ ∀s∈Icc (0:ℝ) 1,
 let G:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Q s) μ ν κ ε y
 let D:=c30rTod5NativePositiveRindlerWeightedZoom (g s) μ ν κ (ε,y)
 EqOn G D U ∧ ∀z∈c30rTod5ClosedRectangularPhysicalComparisonBox B R A,
 IsUnit (G z).det ∧ C30RLead14OriginalWeightedReserve G φ z a b C L

private theorem c30r_tod6_the_true_canonical_family_wall_is_paid_in_the_same_physical_box
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)(X:E→M)(g:ℝ→Cov2)(O:Opens E)(κ μ ν B:ℝ)(K:Set Ω)(y:Ω)
 (mp:0<μ)(np:0<ν)(kp:0<κ)(bp:0≤B)(yk:y∈K)(center:c30rTod5LiftArmScreen y∈O)
 (sm:∀s∈Icc (0:ℝ) 1,∀x∈O,∀i j:Ix4,ContDiffAt ℝ ∞ (fun q:ℝ×E=>g q.1 q.2 i j) (s,x))
 (split:∀s∈Icc (0:ℝ) 1,c30rTod6EveryActualCanonicalAxisSplitsIntoItsOwnPositiveNormalScaleAndScreen (g s (c30rTod5LiftArmScreen y)))
 (jets:∀Z:Set E,IsCompact Z→(∀z∈Z,0<axisRead 1 z)→c30rTod6UniformActualSharpRindlerJets H Q X g O κ μ ν K Z):
 c30rTod6TrueCanonicalFamilyHasItsFixedPhysicalWeightedEndBox H Q X g O κ μ ν y B:=by
 classical
 obtain ⟨ca,cp,δ,dp,a,b,c,L,rp,ap,a0,b0,c0,lp,w⟩:=
  c30rTod6_one_angular_mark_of_a_genuine_signed_canonical_family_has_one_closed_scale_and_all_weighted_wall_prices_uniform_over_the_entire_physical_parameter g O y μ ν κ B mp np kp bp center sm split
 let cr:=(2*κ)⁻¹;let R:=1+(2*B+2)/cr;let A:=1+(2*B+2)/ca
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
 let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
 obtain ⟨d,ep,j⟩:=jets Z (c30rTod5_the_actual_four_dimensional_comparison_box_is_compact_in_the_true_linear_physical_slots B R A) (fun z h=>(Real.exp_pos _).trans_le h.2.1.1)
 obtain ⟨_,_,jet⟩:=j 2
 refine ⟨ca,cp,min δ d,lt_min dp ep,a,b,c,L,rp,ap,a0,b0,c0,lp,?_⟩
 intro φ₀ ε he f U
 obtain ⟨uo,zU,actual,eq,_⟩:=jet ε ⟨he.1,he.2.trans (min_le_right _ _)⟩ y yk
 refine ⟨uo,zU,actual,?_⟩
 intro s hs G D
 refine ⟨eq s hs,?_⟩
 intro z hz
 obtain ⟨_,det,res⟩:=w s hs ε ⟨he.1.le,he.2.trans (min_le_left _ _)⟩ z hz
 have sd:EqOn D G U:=fun z h=>(eq s hs h).symm
 exact ⟨(sd (zU hz)) ▸ det,c30rTod5_same_true_ambient_metric_and_comparison_clock_germs_keep_all_weighted_reserve_on_the_retained_open_room D G φ φ U uo sd (fun _ _=>rfl) z (zU hz) a b c L res⟩

private theorem c30r_tod6_true_foot_projected (y:Ω)(K:Set E)(h:c30rTod5LiftArmScreen y∈K):
 y∈(fun x:E=>(x 2,x 3)) '' K:=by
 refine ⟨c30rTod5LiftArmScreen y,h,?_⟩
 ext <;> simp [c30rTod5LiftArmScreen,eAxis]

theorem c30rTod6_a_true_mixed_normal_end_pays_the_whole_canonical_parameter_familys_native_weighted_reserve_in_a_single_fixed_positive_rectangular_box_of_its_original_physical_writer
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {Y₀:Ω×C→M}{κ:ℝ}{i:C}{A:OriginalCountedPhysicalRindlerPatch H Y₀ κ i}(W:OriginalCountedSignedSharpRindlerRoom Q adm A)
 (μ ν B:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(bp:0≤B):
 c30rTod6TrueCanonicalFamilyHasItsFixedPhysicalWeightedEndBox H Q A.X W.g W.O κ μ ν (A.θ i) B:=by
 let y:=A.θ i
 let p:=c30rTod5LiftArmScreen y
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.g y
 let V:=physicalSharpArmAxis (W.vel p)
 have pk:p∈W.K:=W.cast_foot i W.center
 have pO:p∈W.O:=by simpa only [zero_smul,add_zero] using W.inside p pk 0 ⟨le_rfl,W.pos.le⟩
 have g₀:=c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label H Y₀ κ A
 refine c30r_tod6_the_true_canonical_family_wall_is_paid_in_the_same_physical_box H Q A.X W.g W.O κ μ ν B _ y mp np kp bp (c30r_tod6_true_foot_projected y W.K pk) pO W.signed ?_
  (c30rTod6_the_entire_actual_canonical_family_of_a_mixed_positive_gravity_end_pays_one_common_compact_price_for_every_finite_jet_of_its_true_normalized_metric Q adm W μ ν mp np)
 intro s hs
 obtain ⟨_,_,Lp,read⟩:=W.exact_zero s hs
 have hl:0≤(1-s)/(1+s):=div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
 exact c30r_the_sharp_axis_of_the_original_Q_has_its_own_true_positive_screen (W.g s p) γ V ((1-s)/(1+s)) _ hl Lp (g₀.2.1 i A.center) g₀.2.2 read

theorem c30rTod6_a_true_ordinary_normal_end_pays_the_whole_canonical_parameter_familys_native_weighted_reserve_in_a_single_fixed_positive_rectangular_box_of_its_original_physical_writer
 [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)
 {J:ℝ→ℝ×C→M}{κ T:ℝ}{i:C}{A:ActualNativeGaussianFermiWriter H J κ T i}(W:OriginalCountedSignedSharpOrdinaryRoom Q adm A)
 (μ ν B:ℝ)(mp:0<μ)(np:0<ν)(kp:0<κ)(bp:0≤B):
 c30rTod6TrueCanonicalFamilyHasItsFixedPhysicalWeightedEndBox H Q (actualArmSpacetimeRead J κ i) W.g W.O κ μ ν ((chartAt Ω i) i) B:=by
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
 refine c30r_tod6_the_true_canonical_family_wall_is_paid_in_the_same_physical_box H Q _ W.g W.O κ μ ν B _ y mp np kp bp (c30r_tod6_true_foot_projected y W.K pk) pO W.signed ?_
  (c30rTod6_the_entire_actual_canonical_family_of_an_ordinary_positive_gravity_end_pays_one_common_compact_price_for_every_finite_jet_of_its_true_normalized_metric Q adm W μ ν mp np)
 intro s hs
 obtain ⟨_,_,Lp,read⟩:=W.exact_zero s hs
 have hl:0≤(1-s)/(1+s):=div_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
 exact c30r_the_sharp_axis_of_the_original_Q_has_its_own_true_positive_screen (W.g s p) γ V ((1-s)/(1+s)) _ hl Lp sy po read
end
end EMClassification.C30RSeatEnds

#print axioms EMClassification.C30RSeatEnds.c30rTod6_a_true_mixed_normal_end_pays_the_whole_canonical_parameter_familys_native_weighted_reserve_in_a_single_fixed_positive_rectangular_box_of_its_original_physical_writer
#print axioms EMClassification.C30RSeatEnds.c30rTod6_a_true_ordinary_normal_end_pays_the_whole_canonical_parameter_familys_native_weighted_reserve_in_a_single_fixed_positive_rectangular_box_of_its_original_physical_writer
