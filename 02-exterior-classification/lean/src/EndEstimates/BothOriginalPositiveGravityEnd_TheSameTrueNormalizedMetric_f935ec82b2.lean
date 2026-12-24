import C30RTod6EveryFiniteJetOfTheSameTrueOriginalPhysicalRindlerBlowupIsUniformOnItsWholeCompactAngularAndSpacetimeWindow
import C30RTod5TheTrueBufferedOldRimReserveIsUnchangedOnEveryLaterRegisteredNativeMetricAndClockGermR2
import C30RTod5TheActualNonstationaryRindlerRectanglePaysTheSameOldGraphItsOriginalCentralTimeAngleWithoutAnyBoundarySlopeR4

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.SpinClifford Tod3.SpinWeak
open TopologicalSpace
open scoped BigOperators Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "Bil" => (Ω→L[ℝ]Ω→L[ℝ]ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

/-- The regular frame in the interior test is the literal normalized pull
of the original spacetime metric. All constants are fixed before the physical
scale and the solution graph. The last conclusion is the central time-angle
on that very maximal graph; no boundary-angle or externally priced metric jets. -/
def c30rTod6TheNormalizedTrueFiniteEndHasItsOwnFixedWindowCentralAngle
 (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(O:Opens E)(κ μ ν:ℝ)(y:Ω)(B:ℝ):Prop:=
 let cr:=(2*κ)⁻¹
 let R:=1+(2*B+2)/cr
 ∃ca>0,let A:=1+(2*B+2)/ca
 let K:={x:SpaceModel| |c30rTod5FiniteComparisonLog R x|≤R ∧ |x 1|≤A ∧ |x 2|≤A}
 let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
 ∃η>0,∃a b c L M₀:ℝ, 0≤a ∧ 0≤b ∧ 0≤c ∧ 0<L ∧ 1≤M₀ ∧ ∀ε∈Ioc (0:ℝ) η,
 let G:=c30rTod6OriginalPhysicalPositiveZoom X H.g μ ν κ ε y
 let f:=fun z:E=>c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z
 (∀z∈c30rTod5ClosedRectangularPhysicalComparisonBox B R A,
   f z∈O ∧ X (f z)∈H.outside ∧ IsUnit (G z).det ∧ C30RLead14OriginalWeightedReserve G φ z a b c L) ∧
 ∀(U:Set SpaceModel)(W:Set E)(h:SpaceModel→ℝ)(n:SpaceModel→E),
 let j:=actualGraphTiltedRepackImmersion h
 IsOpen U→IsOpen W→K⊆U→(∀z∈W,0<axisRead 1 z)→
 (∀i k,ContDiffOn ℝ ∞ (fun z=>G z i k) W)→(∀z∈W,IsUnit (G z).det)→
 (∀z∈W,(G z).transpose=G z)→(∀z∈W,∃I:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (I u) (I v))→
 (∀z∈W,0<graphActualClockSquare G φ z)→
 ContDiffOn ℝ ∞ h U→ContDiffOn ℝ ∞ n U→MapsTo j U W→(∀x∈K,|h x|≤B)→
 (∀x∈U,chartB G (j x) (n x) (n x)= -1 ∧ (∀r,chartB G (j x) (n x) (fderiv ℝ j x r)=0) ∧
  actualGraphImmersionMaximalGauge G j n x=0 ∧ chartB G (j x) (eAxis 0) (eAxis 0)<0 ∧ chartB G (j x) (n x) (eAxis 0)<0)→
 ∀x:SpaceModel,x 0=1→x 1=0→x 2=0→-chartB G (j x) (n x) (graphActualTemporalObserver G (axisRead 0) (j x))≤M₀

private theorem tod6_the_original_metric_jet_reserve_enters_the_actual_maximal_graph_comparison
 (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(g:Cov2)(O:Opens E)(y:Ω)(γ:Bil)(κ μ ν B:ℝ)
 (kp:0<κ)(mp:0<μ)(np:0<ν)(bp:0≤B)(py:c30rTod5LiftArmScreen y∈O)
 (sm:∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) O)
 (phys:∀z∈O,0<z 0→0<z 1→X z∈H.outside ∧ g z=restMassActualNativeSpacetimeTensorPull X H.g z)
 (sym:∀u v,γ u v=γ v u)(positive:∀u:Ω,u≠0→0<γ u u)
 (split:∀u v:E,chartB g (c30rTod5LiftArmScreen y) u v=(u 0*v 1+u 1*v 0)/2+γ (u 2,u 3) (v 2,v 3)):
 c30rTod6TheNormalizedTrueFiniteEndHasItsOwnFixedWindowCentralAngle H X O κ μ ν y B:=by
 classical
 let K₀:Set Ω:={y}
 have fact:∀x∈K₀,∀i j:Ix4,g (c30rTod5LiftArmScreen x) i j=(1:ℝ)/2*(eAxis i 0*eAxis j 1+eAxis i 1*eAxis j 0)+γ (eAxis i 2,eAxis i 3) (eAxis j 2,eAxis j 3):=by
  intro x hx i j
  have eq:x=y:=hx
  subst x
  have v:=split (eAxis i) (eAxis j)
  rw [chartB_axes] at v
  linarith only [v]
 obtain ⟨ca,cp,δ,dp,a,b,c,L,Rp,Ap,ap,bp₁,cc,lp,data⟩:=
  c30rTod5_each_actual_signed_rindler_room_produces_its_own_uniform_weighted_comparison_at_all_true_scaled_positive_events_in_the_four_native_lines
   g O O.isOpen sm K₀ Set.univ isCompact_singleton isOpen_univ (subset_univ _) (fun _=>1) (fun _=>γ) B μ ν κ bp mp np kp
   (fun x hx=>(show x=y from hx) ▸ py) (fun _ _=>zero_lt_one) (fun _ _=>sym) (fun _ _=>positive) contDiffOn_const (fun _ _=>contDiffOn_const) fact
 let cr:=(2*κ)⁻¹;let R:=1+(2*B+2)/cr;let A:=1+(2*B+2)/ca
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
 have pos:∀z∈Z,0<axisRead 1 z:=fun z h=>(Real.exp_pos _).trans_le h.2.1.1
 let φ:=c30rTod5TrueRectangularLogWallClock cr ca (B+1)
 obtain ⟨d,dp₁,words⟩:=c30rTod6_the_actual_original_physical_rindler_metric_on_fixed_compact_spacetime_windows_and_all_admitted_angular_feet_owns_its_own_second_third_and_every_finite_coordinate_jet H X g O μ ν κ mp np K₀ Z isCompact_singleton
   (c30rTod5_the_actual_four_dimensional_comparison_box_is_compact_in_the_true_linear_physical_slots B R A)
   (fun x hx=>(show x=y from hx) ▸ py) pos sm phys
 obtain ⟨C₀,_CP,rules⟩:=words 3
 have crp:0<cr:=inv_pos.mpr (mul_pos (by norm_num) kp)
 obtain ⟨M₀,m1,mid⟩:=c30rTod5_the_actual_nondegenerate_rectangular_maximal_graph_pays_its_true_central_time_angle_without_a_boundary_slope B cr ca a b c L bp crp cp ap bp₁ cc lp
 refine ⟨ca,cp,min δ d,lt_min dp dp₁,a,b,c,L,M₀,ap,bp₁,cc,lp,m1,?_⟩
 intro e he G f
 have eo:e∈Ioc (0:ℝ) δ:=⟨he.1,he.2.trans (min_le_left _ _)⟩
 have en:e∈Ioc (0:ℝ) d:=⟨he.1,he.2.trans (min_le_right _ _)⟩
 have full(z:E)(hz:z∈Z):f z∈O ∧ X (f z)∈H.outside ∧ IsUnit (G z).det ∧ C30RLead14OriginalWeightedReserve G φ z a b c L:=by
  obtain ⟨_,det,_,rd⟩:=data e eo y (mem_singleton y) z hz
  obtain ⟨o,h,eq,_⟩:=rules e en y (mem_singleton y) z hz
  have eq':c30rTod5NativePositiveRindlerWeightedZoom g μ ν κ (e,y)=ᶠ[𝓝 z]G:=eq.symm
  obtain ⟨V,sub,vo,vz⟩:=_root_.mem_nhds_iff.mp eq'
  have eqz:=eq'.self_of_nhds
  refine ⟨o,h,eqz ▸ det,?_⟩
  exact c30rTod5_same_true_ambient_metric_and_comparison_clock_germs_keep_all_weighted_reserve_on_the_retained_open_room
    _ G φ φ V vo (fun _ h=>sub h) (fun _ _=>rfl) z vz a b c L rd
 refine ⟨full,?_⟩
 intro U W h n j ou ow ku rad sm₁ det sy lor tq ws ns jW ht geo
 exact mid G U W h n ou ow ku rad sm₁ det sy lor tq ws ns jW ht geo (fun z hz=>(full z hz).2.2.2)

theorem c30rTod6_each_genuine_mixed_rindler_writer_supplies_the_actual_four_dimensional_weighted_reserve_and_central_angle_without_a_boundary_slope
 {H:ClassificationInput (M:=M) (S:=S)}{Y:Ω×C→M}{κ:ℝ}{i:C}
 (A:OriginalCountedPhysicalRindlerPatch H Y κ i)(μ ν B:ℝ)(kp:0<κ)(mp:0<μ)(np:0<ν)(bp:0≤B):
 c30rTod6TheNormalizedTrueFiniteEndHasItsOwnFixedWindowCentralAngle H A.X A.O κ μ ν (A.θ i) B:=by
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.g (A.θ i)
 have sym:∀u v,γ u v=γ v u:=(c30rTod5_the_single_true_mixed_rindler_chart_writes_a_smooth_symmetric_screen_positive_at_its_own_original_label H Y κ A).2.1 i A.center
 obtain ⟨f,pg⟩:=A.true_block
 exact tod6_the_original_metric_jet_reserve_enters_the_actual_maximal_graph_comparison H A.X A.g A.O (A.θ i) γ κ μ ν B kp mp np bp (A.in_chart (A.foot i A.center))
  (fun k j=>(A.smooth k j).1) (fun z hz ha hb=>⟨(A.positive_room z hz ha hb).2.1,(A.positive_room z hz ha hb).2.2.2.1⟩) sym pg f

theorem c30rTod6_each_true_ordinary_gaussian_writer_of_either_time_sign_supplies_the_same_material_rindler_metric_reserve_and_central_angle
 [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
 {H:ClassificationInput (M:=M) (S:=S)}(J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C)
 (A:ActualNativeGaussianFermiWriter H J κ T i)(μ ν B:ℝ)(kp:0<κ)(mp:0<μ)(np:0<ν)(bp:0≤B):
 c30rTod6TheNormalizedTrueFiniteEndHasItsOwnFixedWindowCentralAngle H (actualArmSpacetimeRead J κ i) A.O κ μ ν ((chartAt Ω i) i) B:=by
 let y:=(chartAt Ω i) i;let p:=c30rTod5LiftArmScreen y
 let γ:=c30rTod5GenuineMixedLimitingAngularGram A.G y
 obtain ⟨pos,split⟩:=c30rTod5_the_missing_vertex_of_the_actual_native_arm_has_a_strict_positive_screen_and_the_same_split_null_block H J κ T i A
 obtain ⟨_,_,_,_,_,_,sy⟩:=A.form
 have sym(a b:Ω):γ a b=γ b a:=by
  change chartB A.G p (c30rTod5LiftArmScreen a) (c30rTod5LiftArmScreen b)=chartB A.G p (c30rTod5LiftArmScreen b) (c30rTod5LiftArmScreen a)
  rw [chartB_eval,chartB_eval,Finset.sum_comm]
  congr 1;funext j;apply Finset.sum_congr rfl;intro k _
  rw [sy p k j,mul_comm ((c30rTod5LiftArmScreen a) k) ((c30rTod5LiftArmScreen b) j)]
 exact tod6_the_original_metric_jet_reserve_enters_the_actual_maximal_graph_comparison H (actualArmSpacetimeRead J κ i) A.G A.O y γ κ μ ν B kp mp np bp A.center
   (fun k j=>(A.differentiable k j).1) (fun z hz ha hb=>⟨(A.raw z hz ha hb).2.1,(A.raw z hz ha hb).2.2.1⟩) sym pos split
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_each_genuine_mixed_rindler_writer_supplies_the_actual_four_dimensional_weighted_reserve_and_central_angle_without_a_boundary_slope
#print axioms EMClassification.C30RSeatEnds.c30rTod6_each_true_ordinary_gaussian_writer_of_either_time_sign_supplies_the_same_material_rindler_metric_reserve_and_central_angle
