import C30RSeatEndsTheActualAxisOfEveryFullOrPartlyMissingReceivingRindlerRoomCarriesItsOwnSmoothPositiveRadialWeightAndFullPositiveCanonicalAngularBlockForThePhysicalPowerBarrierR2
import C30RSeatEndsTheTrueMovingTwoAxisComparisonCapEqualsItsActualSignedNormalAndAngularBlocksOnTheFullOpenReceivingRatioGerm
import C30RSeatEndsTheSameActualOpenPositiveRindlerWedgeThatReadsTheCanonicalFourFieldHasSymmetryAndTrueSmoothMetricJetsAfterItsPhysicalReceivingBlowupAtEveryNonzeroRatio
import C30RSeatEndsBothKindsOfTheOriginalMixedRindlerEndPayTheUniformFirstDerivativeErrorOfTheirActualNonlinearADMSwitchAgainstTheParameterizedCapAtItsMovingPhysicalAngleBeforeAnyGlobalCoreBoundR6
import C30RSeatEndsTheRetainedUnmodifiedChargedExtremeCollarOfTheOriginalCanonicalExteriorPaysBothStrictPowerGraphCurvaturesAtItsOwnTrueRadiusBeforeAnyOtherDoubleCutIsChosenR2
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

theorem the_same_untouched_physical_two_normal_wedge_pays_the_upper_and_lower_genuine_mean_curvatures_on_its_own_every_small_scale_before_any_choice_of_a_later_cut
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Q.a)(qb:adm.magnetic=Q.b)(qψ:adm.twist=Q.ψ)
 (G:Ω×C→M)(κ η:ℝ)(ep:0<η)(F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
     G ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (G (p,y)))
 (A:∀i:C,OriginalCountedPhysicalRindlerPatch H G κ i)(R:∀i,OriginalCountedSignedSharpRindlerRoom Q adm (A i))
 (U:∀i,OriginalLiteralSignedRindlerPotentialRoom adm (A i))(tr:C→ℝ×ℝ×ℝ)
 (trueRead:∀i,∀y∈(U i).near,let q:=c30rTod5LiftArmScreen ((A i).θ y);tr y=((U i).E₀ q,(U i).B₀ q,(U i).Ψ₀ q))
 (i:C)(Z:Set E)(zc:IsCompact Z)(positive:∀z∈Z,0<axisRead 1 z)(μ ν:ℝ)(mp:0<μ)(np:0<ν)
 (T K:Set Ω)(op:IsOpen T)(kc:IsCompact K)(kt:K⊆T)
 (admit:∀x∈T,x∈(A i).θ.target ∧ (A i).θ.symm x∈(A i).near ∧ (A i).θ.symm x∈(R i).near)
 (charts:∀x∈T,let y:=(A i).θ.symm x;DifferentiableAt ℝ ((A y).θ∘(A i).θ.symm) x)
 (reverse:∀x∈T,let y:=(A i).θ.symm x;DifferentiableAt ℝ ((A i).θ∘(A y).θ.symm) ((A y).θ y))
 (kp:0<κ)(b p:ℝ)(bp:0<b)(pp:0<p)(pl:p<1)
 (window:∀z∈Z,z 1∈Icc (1/2:ℝ) 2 ∧ (z 2,z 3)=(0:Ω))
 (motion:∀x∈T,let y:=(A i).θ.symm x;DifferentiableAt ℝ (fun t:ℝ=>(A i).θ (F (t,y))) 0):

 let ψ:=actualTwoRatioRindlerShape μ ν κ
 let written:=fun (s ε:ℝ)(x:Ω)=>actualRindlerShrunkFourTensor (A i).X Q s ε (c30rTod5LiftArmScreen x) ψ
 let slope:=fun (a:ℝ)(w:E)(k:Ix3)=>if k=0 then c30rTod5ActualNondegenerateScaledPowerSlope b p a (w 1) else 0
 ∃η₀>0,∃cmin>0,∀s∈Icc (0:ℝ) 1,∀x∈K,∀ε∈Ioo (0:ℝ) η₀,∀z∈Z,
 let metric:=written s ε x;let a:=ε^p
 (metric z).det<0 ∧ 0<stationaryGraphPressure metric (slope a) z ∧ 0<stationaryGraphPressure metric (slope (-a)) z ∧
 chartVectorDivergence metric (stationaryGraphNormalCoord metric (slope a)) z≤ -cmin*a ∧
 cmin*a≤chartVectorDivergence metric (stationaryGraphNormalCoord metric (slope (-a))) z:=by
 intro ψ written slope
 let γ:=c30rTod5GenuineMixedLimitingAngularGram (A i).g
 let V:=fun x:Ω=>deriv (fun t:ℝ=>(A i).θ (F (t,(A i).θ.symm x))) 0
 let H₀:=fun (s:ℝ)(x:Ω)=>let t:=tr ((A i).θ.symm x);actualAngularCapCanonicalFactor s (γ x (V x) (V x)) t.1 t.2.1 t.2.2
 let H₂:=fun (s:ℝ)(x:Ω)=>c30rTod5NativeSharpEndScreen (γ x) (V x) (actualAngularCapJitter s)
 let C₀:=fun (s:ℝ)(x:Ω)(k l:Ix4)=>H₀ s x*((eAxis k 0*eAxis l 1+eAxis k 1*eAxis l 0)/2+
      H₂ s x (eAxis k 2,eAxis k 3) (eAxis l 2,eAxis l 3))
 let gAxis:=fun (s:ℝ)(x:Ω)=>(R i).g s (c30rTod5LiftArmScreen x)
 obtain ⟨gs,axis,owned⟩:=the_true_signed_axis_of_each_wholly_or_partly_attained_original_receiver_pays_the_smooth_compact_radial_and_angular_block_for_its_power_barrier_without_any_positivity_assumption_on_a_new_metric
       H adm Q qa qb qψ G κ η ep F fc id₀ act A R U tr trueRead i T admit charts reverse motion
 obtain ⟨δm,dm,a₀,ap,cmb,cp,J,jc,jo,md⟩:=the_genuine_signed_axis_field_itself_pays_one_compact_pressure_chamber_and_both_full_nondegenerate_power_curvatures_for_the_moving_receiving_foot_on_every_unbounded_time_line
       μ ν κ b p mp np kp bp pp pl K T kc op kt gAxis gs axis
 obtain ⟨δr,dr,B,bpos,est⟩:=the_actual_wholly_attained_and_partly_missing_rindler_ends_have_the_full_physical_metric_jet_price_against_the_canonical_screen_and_its_true_angular_velocity_on_one_moving_native_angular_room
        H adm Q qa qb qψ G κ η ep F fc id₀ act A R U tr trueRead i Z zc positive μ ν mp np T K op kc kt admit charts motion
 obtain ⟨δ,dp,ch⟩:=the_actual_signed_inner_comparison_barriers_keep_their_true_pressure_and_mean_curvature_under_the_same_uniform_metric_jet_error_at_arbitrary_events_of_different_installed_late_cuts J jc jo p cmb B pp pl cp bpos
 have powc:ContinuousAt (fun e:ℝ=>e^p) 0:=Real.continuousAt_rpow_const _ _ (Or.inr pp.le)
 have sm0:(0:ℝ)^p<a₀:=by rwa [Real.zero_rpow pp.ne']
 obtain ⟨a,aa,small⟩:=Metric.eventually_nhds_iff.mp (powc.eventually (gt_mem_nhds sm0))
 refine ⟨min (min δ δr) (min δm a),lt_min (lt_min dp dr) (lt_min dm aa),cmb/2,half_pos cp,?_⟩
 intro s ss x hx ε he z hz metric amp
 have eδ:ε∈Ioo (0:ℝ) δ:=⟨he.1,(lt_min_iff.mp (lt_min_iff.mp he.2).1).1⟩
 have er:ε∈Ioo (0:ℝ) δr:=⟨he.1,(lt_min_iff.mp (lt_min_iff.mp he.2).1).2⟩
 have em:ε∈Icc (0:ℝ) δm:=⟨he.1.le,(lt_min_iff.mp (lt_min_iff.mp he.2).2).1.le⟩
 have da:dist ε 0<a:=by simpa only [Real.dist_eq,sub_zero,abs_of_pos he.1] using (lt_min_iff.mp (lt_min_iff.mp he.2).2).2
 have asmall:amp∈Icc (0:ℝ) a₀:=⟨(Real.rpow_pos_of_pos he.1 _).le,(small da).le⟩
 obtain ⟨ft,ho,ha,hb,rate⟩:=est s ss x hx ε er z hz
 let foot:=fun w:E=>x+ε • (axisRead 2 w,axisRead 3 w)
 let lim:=fun w:E=>let m:=gAxis s (foot w);c30rTod5RindlerStationaryPhysicalMatrix (2*μ*ν*m 0 1) (κ*w 1) (actualRindlerAngularBlock m) 0
 let cap:=actualMeasuredRindlerCapInItsMovingAngularRatio C₀ ψ x ε s
 have germ:cap=ᶠ[𝓝 z]lim:=on_the_same_open_angular_ratio_germ_the_physical_canonical_two_normal_cap_equals_the_actual_radial_and_angular_blocks_of_its_own_signed_axis H₀ H₂ gAxis T op s μ ν κ ε x z (owned s ss) ft
 have jet:actualPhysicalFullMetricJet cap z=actualPhysicalFullMetricJet lim z:=
     Prod.ext germ.self_of_nhds (funext fun k=>congrArg (fun l:E→L[ℝ]Matrix Ix4 Ix4 ℝ=>l (eAxis k)) germ.fderiv_eq)
 change ‖actualPhysicalFullMetricJet metric z-actualPhysicalFullMetricJet cap z‖≤B*ε at rate
 rw [jet] at rate
 obtain ⟨ms,sy⟩:=each_true_canonical_rindler_metric_read_in_its_nonzero_angular_and_normal_ratio_chart_is_a_symmetric_smooth_field_on_its_original_positive_neighborhood
     (A i).X Q (R i).g (R i).O (R i).O.isOpen (R i).signed (R i).physical s ε (c30rTod5LiftArmScreen x) z ψ (both_material_normal_ratios_and_the_genuine_receiving_angle_are_smooth_in_the_same_rescaled_rindler_room μ ν κ).1 ss he.1.ne' ho ha hb
 obtain ⟨sylim,dl,qs,lo,up⟩:=md s ss x hx ε em z (window z hz).1 (window z hz).2 amp asmall
 have qp:=qs amp ⟨neg_le_self asmall.1,le_rfl⟩
 have qm:=qs (-amp) ⟨le_rfl,neg_le_self asmall.1⟩
 have down:=ch ε eδ metric lim (slope amp) z (ms.differentiableAt (by simp)) dl qp.1 sy sylim qp.2 rate
 have ups:=ch ε eδ metric lim (slope (-amp)) z (ms.differentiableAt (by simp)) dl qm.1 sy sylim qm.2 rate
 exact ⟨down.1,down.2.1,ups.2.1,down.2.2.1 lo,ups.2.2.2 up⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_untouched_physical_two_normal_wedge_pays_the_upper_and_lower_genuine_mean_curvatures_on_its_own_every_small_scale_before_any_choice_of_a_later_cut
