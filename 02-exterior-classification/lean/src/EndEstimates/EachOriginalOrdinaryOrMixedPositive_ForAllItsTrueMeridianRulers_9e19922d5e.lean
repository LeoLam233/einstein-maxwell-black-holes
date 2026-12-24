import C30RTod6TheSameCountedOrdinaryAndMixedPositiveEndsPayTheOriginalCubeRootLapsePriceInTheirOwnPhysicalMaterialAngularCharts
import C30RTod6EachActualOrdinaryAndMixedPositiveReceiverProducesItsOwnOriginalErnstAndBoostDataAndTheOpenRealParameterDomainOfItsGenuineNormalizedMetric
import C30RTod6TheRealComparisonBaseLapseOfItsOwnNormalizedUnitNormalIsHolderSmallAtEveryTrueRegularFiniteCut
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance TopologicalSpace
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

/-- The transverse physical action itself, in the fixed material angular coordinates. -/
def c30rTod6OriginalMaterialAngularVelocityIF (P:ℝ×Ω→Ω)(z:E):Ω:=
 fderiv ℝ P (0,(z 2,z 3)) (1,0)

def c30rTod6OriginalEndPaysOneLocalKillingAndErnstPrice
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H)
 (X:E→M)(p:E)(U:Opens E)(κ σ:ℝ)(P:ℝ×Ω→Ω):Prop:=
 ∃(room:Opens E)(factor angular:ℝ),p∈room ∧ (room:Set E)⊆U ∧ 0≤factor ∧ 0≤angular ∧
 (∀s∈Icc (0:ℝ) 1,∀z∈c30rTod6GenuineTwoOpenPositiveAxes room,0<c30rGlobalL Qe s (X z) ∧ (c30rGlobalL Qe s (X z))^(1/3:ℝ)≤factor) ∧
 ∀μ ν:ℝ,∀z:E,c30rTod6PhysicalNullRelabel μ ν z∈c30rTod6GenuineTwoOpenPositiveAxes room→
 ContinuousAt (c30rTod6OriginalMaterialAngularVelocityIF P) z ∧
 ‖c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet (c30rTod6OriginalMaterialAngularVelocityIF P z)‖≤angular ∧
 mfderiv STModel STModel X (c30rTod6PhysicalNullRelabel μ ν z)
     (c30rTod6PhysicalNullRelabel μ ν (c30rTod6TrueRegularBoostField (σ*κ) (c30rTod6OriginalMaterialAngularVelocityIF P z) z))=H.T (X (c30rTod6PhysicalNullRelabel μ ν z))

private theorem actualAngularVelocityContinuousIF (P:ℝ×Ω→Ω)(z:E)
 (h:ContDiffAt ℝ ∞ P (0,(z 2,z 3))):ContinuousAt (c30rTod6OriginalMaterialAngularVelocityIF P) z:=by
 let ang:E→L[ℝ]Ω:=(axisRead 2).prod (axisRead 3)
 have c:ContinuousAt (fun v:E=>((0:ℝ),ang v)) z:=continuousAt_const.prodMk ang.continuous.continuousAt
 have g:ContinuousAt (fderiv ℝ P) ((0:ℝ),ang z):=h.continuousAt_fderiv (by simp)
 have dg:ContinuousAt (fun w:E=>fderiv ℝ P ((0:ℝ),ang w)) z:=g.comp (f:=fun v:E=>((0:ℝ),ang v)) c
 change ContinuousAt (fun w:E=>fderiv ℝ P ((0:ℝ),ang w) ((1,0):ℝ×Ω)) z
 exact dg.clm_apply continuousAt_const

private theorem sameAngularLabelsInEveryTrueRulerIF (μ ν:ℝ)(z:E):
 ((c30rTod6PhysicalNullRelabel μ ν z 2,c30rTod6PhysicalNullRelabel μ ν z 3):Ω)=(z 2,z 3):=by
 ext <;> simp [c30rTod6PhysicalNullRelabel,ContinuousLinearMap.smulRight_apply,eAxis,axisRead]

private theorem chooseTheRealCommonSourceIF
 {H:ClassificationInput (M:=M) (S:=S)}(Qe:ActualNormalizedErnstPotentials H)
 (X:E→M)(p:E)(U:Opens E)(κ σ:ℝ)(P:ℝ×Ω→Ω)
 (factor:c30rTod6OriginalComparisonBaseFactorMeasuredOnItsActualPositiveMaterialRoom Qe X p U)
 (A:Set E)(ao:IsOpen A)(pa:p∈A)
 (ps:∀z∈A,ContDiffAt ℝ ∞ P (0,(z 2,z 3)))
 (push:∀μ ν:ℝ,∀z:E,let F:=c30rTod6PhysicalNullRelabel μ ν; F z∈A→0<F z 0→0<F z 1→
  mfderiv STModel STModel X (F z) (F (c30rTod6TrueRegularBoostField (σ*κ) (c30rTod6OriginalMaterialAngularVelocityIF P z) z))=H.T (X (F z))):
 c30rTod6OriginalEndPaysOneLocalKillingAndErnstPrice Qe X p U κ σ P:=by
 obtain ⟨r,rp,_,_,M₀,Mp,inU,priced⟩:=factor
 let vel:=c30rTod6OriginalMaterialAngularVelocityIF P
 let v:=fun z:E=>c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet (vel z)
 have vcont:Continuous (c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet):=by
   exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
 have atp:ContinuousAt (fun z:E=>‖v z‖) p:= (vcont.continuousAt.comp (actualAngularVelocityContinuousIF P p (ps p pa))).norm
 let m:=‖v p‖+1
 have less:∀ᶠ z in 𝓝 p,‖v z‖<m:=atp.tendsto.eventually (isOpen_Iio.mem_nhds (show ‖v p‖<m by dsimp [m];linarith))
 obtain ⟨d₀,dp,inside⟩:=Metric.mem_nhds_iff.mp less
 let room:Opens E:=⟨(ball p r∩ball p d₀)∩A,(isOpen_ball.inter isOpen_ball).inter ao⟩
 refine ⟨room,M₀,m,⟨⟨mem_ball_self rp,mem_ball_self dp⟩,pa⟩,(fun z hz=>inU hz.1.1),Mp.le,by dsimp [m];positivity,?_,?_⟩
 · intro s hs z hz
   have c:=priced z hz.1.1.1 hz.2.1 hz.2.2 s hs
   exact ⟨c.2.2,c.2.1⟩
 · intro μ ν z hz
   let F:=c30rTod6PhysicalNullRelabel μ ν
   have angle:((F z 2,F z 3):Ω)=(z 2,z 3):=sameAngularLabelsInEveryTrueRulerIF μ ν z
   have de:vel (F z)=vel z:=congrArg (fun u:Ω=>fderiv ℝ P (0,u) (1,0)) angle
   have pp:ContDiffAt ℝ ∞ P (0,(z 2,z 3)):=angle ▸ ps (F z) hz.1.2
   refine ⟨actualAngularVelocityContinuousIF P z pp,?_,push μ ν z hz.1.2 hz.2.1 hz.2.2⟩
   have eq:v (F z)=v z:=congrArg c30rTod6OriginalAngularVelocityInTheRegularSpatialSheet de
   change ‖v z‖≤m
   rw [← eq]
   exact (inside hz.1.1.2).le

private theorem originalAngularActionIsSmoothOnItsActualOrdinaryReceiverIF
 [ChartedSpace Ω C][IsManifold PC ∞ C]
 (up:Bool)(P:ℝ×C→C)(ps:ContMDiff (RModel.prod PC) PC ∞ P)(id₀:∀q,P (0,q)=q)
 (i:C)(u:Ω)(hu:u∈(chartAt Ω i).target):
 ContDiffAt ℝ ∞ (c30rTod6OrdinaryPhysicalAngularMotion up P i) (0,u):=by
 let e:=chartAt Ω i
 let t:ℝ×Ω→ℝ:=fun x=>orientedStationaryTime up x.1
 have ts:ContDiff ℝ ∞ t:=by cases up <;> simp only [t,orientedStationaryTime,ite_true,ite_false,Bool.false_eq_true] <;> fun_prop
 have zs:ContDiff ℝ ∞ (fun v:ℝ×Ω=>v.2):=contDiff_snd
 have ec:ContMDiffAt PC PC ∞ e.symm u:=(contMDiffOn_chart_symm (I:=PC) (x:=i)).contMDiffAt (e.open_target.mem_nhds hu)
 have sr:ContMDiffAt 𝓘(ℝ,ℝ×Ω) PC ∞ (fun v=>P (t v,e.symm v.2)) (0,u):=
  ps.contMDiffAt.comp _ ((contMDiffAt_iff_contDiffAt.mpr ts.contDiffAt).prodMk (ec.comp _ (contMDiffAt_iff_contDiffAt.mpr zs.contDiffAt)))
 have t₀:t (0,u)=0:=by cases up <;> simp [t,orientedStationaryTime]
 have inc:P (t (0,u),e.symm u)∈e.source:=by rw [t₀,id₀];exact e.map_target hu
 have out:ContMDiffAt PC PC ∞ e (P (t (0,u),e.symm u)):=(contMDiffOn_chart (I:=PC) (x:=i)).contMDiffAt (e.open_source.mem_nhds inc)
 have outPull:ContMDiffAt 𝓘(ℝ,ℝ×Ω) PC ∞ (fun b:ℝ×Ω=>e (P (t b,e.symm b.2))) ((0:ℝ),u):=out.comp ((0:ℝ),u) sr
 exact contMDiffAt_iff_contDiffAt.mp outPull


theorem c30rTod6_the_actual_ordinary_finite_Killing_and_Ernst_fields_bound_the_same_physical_meridian_on_one_open_room_for_every_positive_ruler_pair_in_either_time_hand
 [ChartedSpace Ω C][IsManifold PC ∞ C]
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
 (J:ℝ→ℝ×C→M)(up:Bool)(κ T:ℝ)(kp:κ≠0)(P:ℝ×C→C)
 (ps:ContMDiff (RModel.prod PC) PC ∞ P)(id₀:∀y,P (0,y)=y)
 (i:C)(A:ActualNativeGaussianFermiWriter H J κ T i)
 (foot:∀z∈A.O,(z 2,z 3)∈(chartAt Ω i).target)
 (action:∀z∈A.O,0<z 0→0<z 1→∀s,J (κ*z 0*z 1/2) (Real.log (z 0)/κ+s,P (s,(chartAt Ω i).symm (z 2,z 3)))=
   H.flow.eval (orientedStationaryTime up s) (actualArmSpacetimeRead J κ i z)):
 c30rTod6OriginalEndPaysOneLocalKillingAndErnstPrice Qe (actualArmSpacetimeRead J κ i) (nativeArmOriginalCenter i) A.O κ
 (if up then 1 else -1) (c30rTod6OrdinaryPhysicalAngularMotion up P i):=by
 have pr:=c30rTod6_the_original_ordinary_positive_gaussian_in_either_time_orientation_pays_the_actual_comparison_base_lapse_scale_on_its_own_physical_arm H adm Qe qa qb qψ J up κ T kp P ps id₀ i A foot action
 apply chooseTheRealCommonSourceIF _ _ _ A.O _ _ _ pr A.O A.O.isOpen A.center (fun z hz=>originalAngularActionIsSmoothOnItsActualOrdinaryReceiverIF up P ps id₀ i _ (foot z hz))
 intro μ ν z F here za zb
 have h:=c30rTod6_the_true_ordinary_material_action_in_its_own_subextreme_Gaussian_and_either_time_orientation_drives_the_regular_two_normal_boost_and_its_original_angular_motion H J up κ T kp P ps id₀ i A foot action μ ν z here za zb
 have e:(if up then (1:ℝ) else -1)*κ=(if up then κ else -κ):=by cases up <;>simp
 rw [e];exact h

theorem c30rTod6_the_original_stationary_generator_and_Ernst_factor_on_the_very_same_positive_mixed_arm_pay_its_true_compact_cut_prices_without_choosing_a_stationary_value_at_the_virtual_vertex
 (H:ClassificationInput (M:=M) (S:=S)){τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)
 (Y:Ω×C→M)(κ η:ℝ)(ep:0<η)
 (F:ℝ×C→C)(fc:Continuous F)(id₀:∀y,F (0,y)=y)
 (act:∀p∈truePositiveNormalSquare η,∀s:ℝ,
   (Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
   Y ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (Y (p,y)))
 (i:C)(A:OriginalCountedPhysicalRindlerPatch H Y κ i):
 let θ:=A.θ
 let P:=fun z:ℝ×Ω=>θ (F (z.1,θ.symm z.2))
 c30rTod6OriginalEndPaysOneLocalKillingAndErnstPrice Qe A.X (c30rTod5LiftArmScreen (θ i)) A.O κ 1 P:=by
 intro θ P
 have pr:=c30rTod6_the_original_wholly_or_partly_attained_positive_end_pays_the_true_physical_base_normal_scale_on_its_own_material_room H adm Qe qa qb qψ Y κ η ep F fc id₀ act i A
 obtain ⟨U,op,atp,_,smooth,_,motion⟩:=the_very_same_actual_positive_double_normal_patch_produces_its_signed_original_Killing_vector_with_its_two_genuine_normal_boosts_and_native_angular_time_derivative H Y κ η ep F fc id₀ act i A
 apply chooseTheRealCommonSourceIF _ _ _ A.O _ _ _ pr U op atp smooth
 intro μ ν z F0 here za zb
 have angle:((F0 z 2,F0 z 3):Ω)=(z 2,z 3):=sameAngularLabelsInEveryTrueRulerIF μ ν z
 have pp:ContDiffAt ℝ ∞ P (0,(z 2,z 3)):=angle ▸ smooth (F0 z) here
 have h:=motion (F0 z) here za zb
 rw [c30rTod6_the_real_positive_wedge_original_stationary_field_is_exactly_the_regular_boost_and_the_same_angular_velocity_under_its_true_unequal_null_unit_change κ μ ν P z pp] at h
 simpa only [one_mul,c30rTod6OriginalMaterialAngularVelocityIF,F0,P,θ] using h

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_ordinary_finite_Killing_and_Ernst_fields_bound_the_same_physical_meridian_on_one_open_room_for_every_positive_ruler_pair_in_either_time_hand
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_stationary_generator_and_Ernst_factor_on_the_very_same_positive_mixed_arm_pay_its_true_compact_cut_prices_without_choosing_a_stationary_value_at_the_virtual_vertex
