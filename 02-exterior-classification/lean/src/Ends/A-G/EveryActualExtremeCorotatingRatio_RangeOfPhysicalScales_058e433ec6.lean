import C30RSeatEndsTheTrueExtremeCorotatingEndHasAnAllTimeUniformLinearErrorWithAllNativeDerivativesOfItsPhysicalMetricAndFaradayFieldOnEveryFixedSpatialRatioAnnulusR2
import C30RSeatEndsTheActualExtremeCorotatingLimitingMetricIsOneSmoothTimeIndependentFourMatrixInTheSameTrueLaunchAngleAndItsOwnPositiveRatioWithAnActualNegativeDeterminantThroughoutR2
import C30RSeatEndsTheActualMetricOneJetAndItsUniformPhysicalLorentzDeterminantMarginOnTheInfiniteTimeCylinderFollowFromTheSameAllJetPriceOnItsCompactSpatialFootprint
import C30RSeatEndsCompactnessOfOneOriginalPeriodicTimeSlabAndTheTrueAllTimeConvergenceOfTheFaradayRowsBoundTheirUnscaledValuesOnTheEntireMeasuredAnnulusR2
import C30RSeatEndsTheJointlySmoothPhysicalVelocityOfTheSameExtremeAnnulusSuppliesOneBoundForAllItsFourTrueValuesAndAllItsWrittenFirstDerivativesAtEveryRealTime
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C]


open MeasureTheory

theorem every_true_normalized_extreme_ratio_annulus_owns_a_uniform_original_metric_determinant_and_all_written_metric_Faraday_and_stationary_one_jet_bounds_on_its_entire_physical_time_axis
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (period:∃a>0,∀y∈c.val,P a y=y)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Y ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let j:=fun (r:ℝ)(z:ℝ×↥c.val)=>Q.actualExpBase (V z,r • N z)
 ∀A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i,
 (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)→
 ∀Γ:↥c.val→ℝ,ContMDiff PC RModel ∞ Γ→(∀x,0<Γ x)→ActualOriginalScreenSolenoidalDensity A Γ→
 OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ→
 ∀(W:(x:↥c.val)→TangentSpace PC x)(Φ:↥c.val×ℝ→↥c.val),
 (∀i y:↥c.val,y∈(chartAt Y i).source→chartAt Y i y∈Metric.ball (chartAt Y i i) (A i).d→
 mfderiv PC PC (chartAt Y i) y (W y)=chargedNativePhysicalDriftVector (A i).A (Γ ∘ (chartAt Y i).symm) (chartAt Y i y))→
 ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ→(∀x,Φ (x,0)=x)→
 (∀x,IsMIntegralCurve (fun t=>Φ (x,t)) W)→(∀x s t,Φ (x,s+t)=Φ (Φ (x,s),t))→
 (∀s y,Γ (Φ (y,s))=Γ y)→
 (∀s x,∀v w:TangentSpace PC x,actualOriginalChargedTangentGram A (Φ (x,s))
  (mfderiv PC PC (fun z=>Φ (z,s)) x v) (mfderiv PC PC (fun z=>Φ (z,s)) x w)=actualOriginalChargedTangentGram A x v w)→
 (∃a>0,∀x,Φ (x,a)=x)→
 (∀s y,Γ (D.P.eval s y)=Γ y)→(∀s t y,D.P.eval s (Φ (y,t))=Φ (D.P.eval s y,t))→
 OriginalActualCorotatingChargedGaussianMetric A Γ Φ→
 ∀(i:↥c.val)(K:Set (ℝ×Y)),IsCompact K→K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Y i i) (A i).d→
 let π: E→L[ℝ]ℝ×Y:=(axisRead 1).prod chargedGaussianAngleProjection
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) H.g
 let F:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) H.F
 ∃δ>0,∃ν>0,∃B≥1,∀ε∈Ioo (0:ℝ) δ,∃(O:Set E)(L:E→E),IsOpen O ∧ π ⁻¹' K⊆O ∧
 ContMDiffOn STModel STModel ∞ (X ε) O ∧ MapsTo (X ε) O H.outside ∧
 ContDiffOn ℝ ∞ L O ∧ (∀z∈O,mfderiv STModel STModel (X ε) z (L z)=H.T (X ε z)) ∧
 ∀z,π z∈K→(G ε z).det≤ -ν ∧ ∀i j k,|G ε z i j|≤B ∧ |F ε z i j|≤B ∧ |L z i|≤B ∧
   |chartPartial (fun q=>G ε q i j) z k|≤B ∧ |chartPartial (fun q=>L q i) z k|≤B:=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q j A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static i K kc foot π X G F
 obtain ⟨x,hx⟩:=c.property
 have cx:connectedComponent x=c.val:=hx
 have geom:=(H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed).2.1 x
 letI:CompactSpace ↥c.val:=isCompact_iff_compactSpace.mp (cx ▸ geom.2.1)
 letI:Nonempty ↥c.val:=⟨⟨x,cx ▸ mem_connectedComponent⟩⟩
 letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
 letI:T2Space (edgeOf R.sectionSet):=inferInstanceAs (T2Space (edgeOf R.sectionSet))
 letI:T2Space ↥c.val:=inferInstanceAs (T2Space ↥c.val)
 letI:ConnectedSpace ↥c.val:=isConnected_iff_connectedSpace.mp (cx ▸ geom.2.2.1)
 letI:SecondCountableTopology ↥c.val:=ChartedSpace.secondCountable_of_sigmaCompact Y (M:=↥c.val)
 letI:MeasurableSpace ↥c.val:=borel _
 letI:BorelSpace ↥c.val:=⟨rfl⟩
 let e:=chartAt Y i
 let β:=chargedGaussianAngleProjection
 let room:=Metric.ball (e i) (A i).d
 have ek:room⊆e.target:=fun y hy=>(A i).sub ((A i).ball (Metric.ball_subset_closedBall hy))
 have good:K⊆Ioi (0:ℝ)×ˢe.target:=fun z hz=>⟨(foot hz).1,ek (foot hz).2⟩
 obtain ⟨m,hm⟩:=(kc.image (continuous_fst : Continuous (fun a:ℝ×Y=>a.1))).bddAbove
 let B:=max m 1+1
 have bp:0<B:=by dsimp only [B];have k:=le_max_right m 1;linarith
 let U:=(Ioo (0:ℝ) B)×ˢroom
 have ku:K⊆U:=fun z hz=>⟨⟨(foot hz).1,((hm (mem_image_of_mem Prod.fst hz)).trans (le_max_left _ _)).trans_lt (lt_add_one _)⟩,(foot hz).2⟩
 have uo:IsOpen U:=isOpen_Ioo.prod Metric.isOpen_ball
 let O:=((axisRead 1) ⁻¹' Ioo (0:ℝ) B) ∩ β ⁻¹' e.target
 have oo:IsOpen O:=(isOpen_Ioo.preimage (axisRead 1).continuous).inter (e.open_target.preimage β.continuous)
 have uO:π ⁻¹' U ⊆O:=fun z hz=>⟨hz.1,ek hz.2⟩
 have kO:π ⁻¹' K ⊆O:=fun z hz=>uO (ku hz)
 let plane:=fun w:ℝ×Y=>e (D.P.eval (orientedStationaryTime up w.1) (e.symm w.2))
 let gen:=fun z:Y=>fderiv ℝ plane (0,z) (1,0)
 let V₀:=fun (ε:ℝ)(z:E)=>(ε*orientedStationaryTime up 1) • eAxis 0+(gen (β z)).1 • eAxis 2+(gen (β z)).2 • eAxis 3
 obtain ⟨ηv,vp,r⟩:=each_actual_normalized_corotating_spacetime_writer_is_smooth_inside_the_original_exterior_and_its_own_scaled_generator_maps_to_the_original_Killing_field_on_an_entire_positive_time_cylinder R c up T D ch u V N model A Γ Φ gs gp sm station comm B bp
 obtain ⟨vs,vdata⟩:=r i
 obtain ⟨Vb,Vbp,Vbound⟩:=the_finite_parameter_smooth_original_stationary_velocity_on_the_true_annulus_has_uniform_bounded_native_components_and_first_partials_with_no_time_restriction e.target (Prod.snd '' K) e.open_target (kc.image continuous_snd) (by rintro y ⟨p,pm,rfl⟩;exact (good pm).2) gen (orientedStationaryTime up 1) vs
 obtain ⟨h,hc,he,hn⟩:=the_true_corotating_limiting_four_metric_is_a_single_smooth_function_of_its_same_spatial_ratio_and_launch_angle_everywhere_in_that_positive_native_room A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso static i
 have tiny:U⊆Ioi (0:ℝ)×ˢroom:=fun q h=>⟨h.1.1,h.2⟩
 have all:=both_true_fields_of_the_normalized_zero_gravity_material_end_have_a_uniform_linear_error_in_every_four_dimensional_native_jet_for_the_entire_time_line_on_every_finite_positive_ratio_annulus R c up period T tp D ch u V N model A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per i K kc good
 obtain ⟨ηg,gp₀,gr⟩:=all false
 obtain ⟨ηf,fp₀,fr⟩:=all true
 let η:=min ηg ηv
 have η₀:0<η:=lt_min gp₀ vp
 have vsmall:∀{ε:ℝ},ε∈Ioo 0 η→ε∈Ioo 0 ηv:=fun h=>⟨h.1,h.2.trans_le (min_le_right _ _)⟩
 obtain ⟨δ,δp,δg,ν,np,Bg,Bgp,GB⟩:=the_true_all_time_metric_and_its_original_native_one_jet_share_a_uniform_determinant_gap_and_entry_bound_against_one_smooth_spatial_limit π U K ku uo kc h (fun i j=>(hc i j).mono tiny) (fun q hq=>hn q (foot hq)) _ (fun z hz=>he z (tiny hz)) G η η₀
   (fun ε ep i j z hz=>((rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor (X ε) H.g H.g_smooth O oo (vdata ε (vsmall ep)).1 i j).contDiffAt (oo.mem_nhds (uO hz))).differentiableAt (by simp))
   (by
    intro i j l;obtain ⟨C,cp,help⟩:=gr i j l;exact ⟨C,cp,fun ε e₀ z z₀=>help ε ⟨e₀.1,e₀.2.trans_le (min_le_left _ _)⟩ z z₀⟩)
 obtain ⟨τ,τp,periods⟩:=the_metric_and_Faraday_coefficients_of_the_actual_normalized_corotating_writer_have_a_positive_scaled_time_period_on_every_fixed_positive_ratio_annulus_of_the_same_zero_gravity_end R c up T D ch u V N model period Γ gs.continuous gp Φ
 obtain ⟨ηt,tp₀,pr⟩:=periods B bp
 let ζ:=min ηf (min ηv ηt)
 have zp:0<ζ:=lt_min fp₀ (lt_min vp tp₀)
 have zf:ζ≤ηf:=min_le_left _ _
 have zv:ζ≤ηv:=(min_le_right _ _).trans (min_le_left _ _)
 have zt:ζ≤ηt:=(min_le_right _ _).trans (min_le_right _ _)
 have fb(p:Ix4×Ix4):∃C≥0,∀ε∈Ioo (0:ℝ) (min ζ 1),∀z,π z∈K→|F ε z p.1 p.2|≤C:=by
  obtain ⟨C,cp,base⟩:=fr p.1 p.2 []
  exact the_real_positive_time_period_of_one_reference_scale_and_the_genuine_all_time_zero_order_error_yield_a_uniform_absolute_bound_on_each_original_field_slot_on_the_whole_spatial_annulus O K kc (π ⁻¹' K) rfl kO ζ τ zp τp _ _ C cp
    (fun ε h=>(rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor (X ε) H.F H.F_smooth O oo (vdata ε ⟨h.1,h.2.trans_le zv⟩).1 p.1 p.2).continuousOn)
    (fun ε h z hz=>congrFun (congrFun (pr i ε ⟨h.1,h.2.trans_le zt⟩ z hz.1).2 p.1) p.2)
    (fun ε h z hz=>base ε ⟨h.1,h.2.trans_le zf⟩ z hz)
 choose f₀ fp boundF using fb
 obtain ⟨Bf,Bfp,Fbound⟩:=original_native_finite_scalar_bounds_have_one_nonnegative_upper_bound f₀
 let delta:=min δ (min ζ 1)
 let out:=max 1 (max Bg (max Bf Vb))
 have lG:Bg≤out:=(le_max_left _ _).trans (le_max_right _ _)
 have lF:Bf≤out:=((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
 have lV:Vb≤out:=((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
 refine ⟨delta,lt_min δp (lt_min zp zero_lt_one),ν,np,out,le_max_left _ _,?_⟩
 intro ε ep
 have eδ:ε∈Ioo (0:ℝ) δ:=⟨ep.1,ep.2.trans_le (min_le_left _ _)⟩
 have eζ:ε∈Ioo (0:ℝ) (min ζ 1):=⟨ep.1,ep.2.trans_le (min_le_right _ _)⟩
 have eV:ε∈Ioo (0:ℝ) ηv:=vsmall ⟨ep.1,eδ.2.trans_le δg⟩
 obtain ⟨xs,inside,vx⟩:=vdata ε eV
 have vs₁:ContDiffOn ℝ ∞ (V₀ ε) O:=vs.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z h=>⟨mem_univ _,h.2⟩)
 refine ⟨O,V₀ ε,oo,kO,xs,inside,vs₁,vx,?_⟩
 intro z hz
 have g:=GB ε eδ z hz
 have v:=Vbound ε ⟨ep.1.le,eζ.2.le.trans (min_le_right _ _)⟩ z (mem_image_of_mem Prod.snd hz)
 refine ⟨g.1,?_⟩
 intro i j k
 exact ⟨(g.2 i j).1.trans lG,((boundF (i,j) ε eζ z hz).trans (Fbound _)).trans lF,(v i k).1.trans lV,
    ((g.2 i j).2 k).trans lG,(v i k).2.trans lV⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_true_normalized_extreme_ratio_annulus_owns_a_uniform_original_metric_determinant_and_all_written_metric_Faraday_and_stationary_one_jet_bounds_on_its_entire_physical_time_axis
