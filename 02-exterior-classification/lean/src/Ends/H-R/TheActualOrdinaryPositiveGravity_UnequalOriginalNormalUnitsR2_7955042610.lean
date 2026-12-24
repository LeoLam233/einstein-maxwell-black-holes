import C30RSeatEndsTheUnmodifiedDeepPositiveWedgeOfEitherFullOrPartlyMissingHorizonPaysBothActualPowerGraphCurvaturesAndPressureAtItsOwnTrueRadiusBeforeTheLaterDoubleCutR3
import C30RSeatEndsEveryPositiveOrdinaryGaussianWedgeKeepsItsActualSymmetricSharpScreenAndStrictDoubleNormalWeightOnTheEntirePhysicalReceivingAngularFootR2
import C30RSeatEndsTheTrueUnequalRindlerBlowupOfASignedDoubleNormalAxisWithItsOwnPositiveAngularMetricIsTheActualStaticComparisonFourTensorWithoutChoosingAnotherScreenR2
import C30RSeatEndsTheTrueSignedOrdinaryGaussianOnItsTwoUnequalPhysicalNormalAxesOwnsTheExactNonlinearADMSwitchAndItsUniformFirstJetAgainstItsTransportedPositiveAngularFootR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

theorem the_actual_nonlinear_ADM_interpolation_of_the_true_ordinary_gaussian_on_its_physical_unequal_rindler_axes_carries_both_uniform_power_graph_barriers_with_one_threshold_for_all_actual_deep_cuts
 [ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
 (J₀:ℝ→ℝ×C→M)(κ T₀:ℝ)
 (A:∀i:C,ActualNativeGaussianFermiWriter H J₀ κ T₀ i)(R:∀i,OriginalCountedSignedSharpOrdinaryRoom Q adm (A i))
 (i:C)(Z:Set E)(zc:IsCompact Z)(positive:∀z∈Z,0<axisRead 1 z)(μ ν:ℝ)(mp:0<μ)(np:0<ν)
 (T K:Set Ω)(op:IsOpen T)(kc:IsCompact K)(kt:K⊆T)
 (admit:∀x∈T,x∈(chartAt Ω i).target ∧ (chartAt Ω i).symm x∈(R i).near)
 (kp:0<κ)(b p:ℝ)(bp:0<b)(pp:0<p)(pl:p<1)
 (window:∀z∈Z,z 1∈Icc (1/2:ℝ) 2 ∧ (z 2,z 3)=(0:Ω)):
 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let written:=fun (s ε:ℝ)(x:Ω)=>actualRindlerShrunkFourTensor (actualArmSpacetimeRead J₀ κ i) Q s ε (c30rTod5LiftArmScreen x) ψ
 let slope:=fun (a:ℝ)(w:E)(k:Ix3)=>if k=0 then c30rTod5ActualNondegenerateScaledPowerSlope b p a (w 1) else 0
 ∀χ:E→ℝ,ContDiff ℝ ∞ χ→∃η₀>0,∃cmin>0,∀s∈Icc (0:ℝ) 1,∀x∈K,∀ε∈Ioo (0:ℝ) η₀,∀z∈Z,
 let raw:=written s ε x;let a:=ε^p
 let cap:=fun w:E=>let m:=(R i).g s (c30rTod5LiftArmScreen (x+ε • (axisRead 2 w,axisRead 3 w)));c30rTod5RindlerStationaryPhysicalMatrix (2*μ*ν*m 0 1) (κ*w 1) (actualRindlerAngularBlock m) 0
 ∀metric:Cov2,metric=ᶠ[𝓝 z](fun w=>c30rTod5GenuineNativeTemporalCutoff (raw w) (cap w) (χ w))→
 raw z∈genuineTemporalTerminalMatrixRoom→cap z∈genuineTemporalTerminalMatrixRoom→(metric z).transpose=metric z→
 (metric z).det<0 ∧ 0<stationaryGraphPressure metric (slope a) z ∧ 0<stationaryGraphPressure metric (slope (-a)) z ∧
 chartVectorDivergence metric (stationaryGraphNormalCoord metric (slope a)) z≤ -cmin*a ∧
 cmin*a≤chartVectorDivergence metric (stationaryGraphNormalCoord metric (slope (-a))) z:=by
 intro ψ written slope χ χs
 let lift:=c30rTod5LiftArmScreen
 let gAxis:=fun (s:ℝ)(x:Ω)=>(R i).g s (lift x)
 obtain ⟨gs,owned⟩:=the_true_physical_signed_ordinary_horizon_screen_transports_to_every_angular_foot_of_its_own_receiving_room_without_a_second_chosen_cap_or_an_external_positive_metric H adm Q J₀ κ T₀ A R i T admit
 have pay(s:ℝ)(hs:s∈Icc (0:ℝ) 1)(x:Ω)(hx:x∈T):0<gAxis s x 0 1 ∧ 0<(actualRindlerAngularBlock (gAxis s x)).det ∧ (actualRindlerAngularBlock (gAxis s x)).transpose=actualRindlerAngularBlock (gAxis s x) ∧
    ∀w:E,let j:=normalizedRindlerShapeJacobian ψ w
    j.transpose * gAxis s x*j=c30rTod5RindlerStationaryPhysicalMatrix (2*μ*ν*gAxis s x 0 1) (κ*w 1) (actualRindlerAngularBlock (gAxis s x)) 0:=by
    obtain ⟨h,hp,G,sy,po,read⟩:=owned s hs x hx
    obtain ⟨h0,h1,h2,price⟩:=the_two_ratio_receiving_Jacobian_of_the_actual_split_angular_axis_reads_the_true_static_pressure_comparison_matrix_with_its_original_positive_screen (gAxis s x) h G hp sy po read
    exact ⟨h0,h1,h2,price μ ν κ⟩
 have axis(s:ℝ)(hs:s∈Icc (0:ℝ) 1)(x:Ω)(hx:x∈T):0<gAxis s x 0 1 ∧ 0<(actualRindlerAngularBlock (gAxis s x)).det ∧ (actualRindlerAngularBlock (gAxis s x)).transpose=actualRindlerAngularBlock (gAxis s x):=
    ⟨(pay s hs x hx).1,(pay s hs x hx).2.1,(pay s hs x hx).2.2.1⟩
 obtain ⟨δm,dm,a₀,ap,cmb,cp,J,jc,jo,md⟩:=the_genuine_signed_axis_field_itself_pays_one_compact_pressure_chamber_and_both_full_nondegenerate_power_curvatures_for_the_moving_receiving_foot_on_every_unbounded_time_line
       μ ν κ b p mp np kp bp pp pl K T kc op kt gAxis gs axis
 obtain ⟨δr,dr,B,bpos,est⟩:=the_true_ordinary_positive_gravity_gaussian_wedge_owns_the_uniform_first_jet_error_of_its_nonlinear_ADM_switch_in_the_actual_unequal_normal_units_of_its_stationary_end H adm Q J₀ κ T₀ A R i Z zc positive μ ν mp np T K op kc kt admit kp χ χs
 obtain ⟨δ,dp,ch⟩:=the_actual_signed_inner_comparison_barriers_keep_their_true_pressure_and_mean_curvature_under_the_same_uniform_metric_jet_error_at_arbitrary_events_of_different_installed_late_cuts J jc jo p cmb B pp pl cp bpos
 have powc:ContinuousAt (fun e:ℝ=>e^p) 0:=Real.continuousAt_rpow_const _ _ (Or.inr pp.le)
 have sm0:(0:ℝ)^p<a₀:=by rwa [Real.zero_rpow pp.ne']
 obtain ⟨a,aa,small⟩:=Metric.eventually_nhds_iff.mp (powc.eventually (gt_mem_nhds sm0))
 refine ⟨min (min δ δr) (min δm a),lt_min (lt_min dp dr) (lt_min dm aa),cmb/2,half_pos cp,?_⟩
 intro s ss x hx ε he z hz raw amp cap metric receive safeR safeM sy
 have eδ:ε∈Ioo (0:ℝ) δ:=⟨he.1,(lt_min_iff.mp (lt_min_iff.mp he.2).1).1⟩
 have er:ε∈Ioo (0:ℝ) δr:=⟨he.1,(lt_min_iff.mp (lt_min_iff.mp he.2).1).2⟩
 have em:ε∈Icc (0:ℝ) δm:=⟨he.1.le,(lt_min_iff.mp (lt_min_iff.mp he.2).2).1.le⟩
 have da:dist ε 0<a:=by simpa only [Real.dist_eq,sub_zero,abs_of_pos he.1] using (lt_min_iff.mp (lt_min_iff.mp he.2).2).2
 have asmall:amp∈Icc (0:ℝ) a₀:=⟨(Real.rpow_pos_of_pos he.1 _).le,(small da).le⟩

 let foot:=fun w:E=>x+ε • (axisRead 2 w,axisRead 3 w)
 have whereZ:foot z∈T:=by
    have zero:(axisRead 2 z,axisRead 3 z)=(0:Ω):=(window z hz).2
    simpa only [foot,zero,smul_zero,add_zero] using (kt hx:x∈T)
 obtain ⟨ho,ha,hb,reg⟩:=est s ss x hx ε er z hz
 have rate:=reg whereZ
 let mix:Cov2:=fun w=>c30rTod5GenuineNativeTemporalCutoff (raw w) (cap w) (χ w)
 have jet:actualPhysicalFullMetricJet metric z=actualPhysicalFullMetricJet mix z:=
     Prod.ext receive.self_of_nhds (funext fun k=>congrArg (fun l:E→L[ℝ]Matrix Ix4 Ix4 ℝ=>l (eAxis k)) receive.fderiv_eq)
 change ‖actualPhysicalFullMetricJet mix z-actualPhysicalFullMetricJet cap z‖≤B*ε at rate
 rw [←jet] at rate
 obtain ⟨ms,_⟩:=each_true_canonical_rindler_metric_read_in_its_nonzero_angular_and_normal_ratio_chart_is_a_symmetric_smooth_field_on_its_original_positive_neighborhood
     (actualArmSpacetimeRead J₀ κ i) Q (R i).g (R i).O (R i).O.isOpen (R i).signed (R i).physical s ε (c30rTod5LiftArmScreen x) z ψ (both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1 ss he.1.ne' ho ha hb
 obtain ⟨sylim,dl,qs,lo,up⟩:=md s ss x hx ε em z (window z hz).1 (window z hz).2 amp asmall
 have capD:DifferentiableAt ℝ cap z:=dl
 have together:DifferentiableAt ℝ (fun w:E=>(raw w,cap w,χ w)) z:=
   (ms.differentiableAt (by simp)).prodMk (capD.prodMk (χs.differentiable (by simp) z))
 have under:(raw z,cap z,χ z)∈genuineTemporalTerminalSwitchRoom:=⟨safeR,safeM,Set.mem_univ _⟩
 obtain ⟨_,opened,swSmooth,_⟩:=the_same_nonlinear_physical_ADM_rim_switch_and_its_actual_first_jet_are_smooth_on_their_own_open_temporal_Lorentz_room
 have inner:DifferentiableAt ℝ genuineTemporalTerminalSwitch (raw z,cap z,χ z):=(swSmooth.contDiffAt (opened.mem_nhds under)).differentiableAt (by simp)
 have mixed := inner.comp (f:=fun w:E=>(raw w,cap w,χ w)) z together
 have diff:DifferentiableAt ℝ metric z:=mixed.congr_of_eventuallyEq receive
 have qp:=qs amp ⟨neg_le_self asmall.1,le_rfl⟩
 have qm:=qs (-amp) ⟨le_rfl,neg_le_self asmall.1⟩
 have down:=ch ε eδ metric cap (slope amp) z diff dl qp.1 sy sylim qp.2 rate
 have ups:=ch ε eδ metric cap (slope (-amp)) z diff dl qm.1 sy sylim qm.2 rate
 exact ⟨down.1,down.2.1,ups.2.1,down.2.2.1 lo,ups.2.2.2 up⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_nonlinear_ADM_interpolation_of_the_true_ordinary_gaussian_on_its_physical_unequal_rindler_axes_carries_both_uniform_power_graph_barriers_with_one_threshold_for_all_actual_deep_cuts
