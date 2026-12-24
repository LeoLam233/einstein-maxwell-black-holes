import C30RSeatEndsTheOrdinaryNormalizedMaterialGaussianOfEveryActuallyCountedPositiveGravityEndPaysItsWholeSignedSharpFamilyWithAllRindlerOrdersInItsOriginalAngularRoomsR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open TopologicalSpace Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "PC" => 𝓘(ℝ,ℝ×ℝ)
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]


variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
theorem every_actual_ordinary_positive_gravity_end_keeps_its_original_stationary_motion_and_real_period_on_the_identical_sharp_material_room
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∀i:↥c.val,∃A:ActualNativeGaussianFermiWriter H J κ T i,
  (∀z∈A.O,(z 2,z 3)∈(chartAt Ω i).target) ∧
  (∀z∈A.O,0<z 0→0<z 1→∀s,J (κ*z 0*z 1/2) (Real.log (z 0)/κ+s,D.P.eval s ((chartAt Ω i).symm (z 2,z 3)))=
   H.flow.eval (orientedStationaryTime up s) (actualArmSpacetimeRead J κ i z)) ∧
  (∀z∈A.O,0<z 0→0<z 1→actualArmSpacetimeRead J κ i (gncActualFourQuadrantBoost (Real.exp (κ*T)) z)=
   H.flow.eval (orientedStationaryTime up T) (actualArmSpacetimeRead J κ i z)) ∧ Nonempty (OriginalCountedSignedSharpOrdinaryRoom Qe adm A):=by
 classical
 letI:ChartedSpace Ω ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
 intro Q J i
 obtain ⟨A,foot,act,ret⟩:=the_same_normalized_positive_gravity_ordinary_material_end_owns_a_complete_signed_Rindler_field_reader_on_each_original_angular_room_and_the_real_stationary_action_at_all_times R c up T tp D ch u V N κ kp model i
 let P:=fun z:ℝ×↥c.val=>D.P.eval z.1 z.2
 have ps:ContMDiff (RModel.prod PC) PC ∞ P:=model.2.2.2.2.2.2.2.2.1
 let x:=nativeArmOriginalCenter i
 let X:=actualArmSpacetimeRead J κ i
 let Vel:=genuineMaterialActionGenerator (originalSignedAngularBoostInTheTrueMaterialPlane up κ P i)
 let θ:=chartAt Ω i
 obtain ⟨O,e,b,ψ,op,oc,sub,actual,good,rank⟩:=
  the_same_original_positive_gravity_ordinary_gaussian_reader_has_a_joint_signed_Ernst_metric_through_the_two_axes_and_its_exact_angular_rank_one_screen_for_the_whole_deformation H adm Qe qa qb qψ J up κ T kp.ne' P ps D.P.zero i A foot act
 let g:=fun (s:ℝ)(z:E)(k l:Ix4)=>actualSharpEightValue (originalSharpSpacetimeBookEight k l (writtenOriginalSignedSharpBook A.G Vel e b ψ (s,z)))
 let N':Opens E:=⟨O,op⟩
 let S':Ω→E:=c30rTod5LiftArmScreen
 have sc:Continuous S':=continuous_fst.smul continuous_const |>.add (continuous_snd.smul continuous_const)
 have so:IsOpen (S' ⁻¹' O):=op.preimage sc
 have oc':S' (θ i)∈O:=oc
 obtain ⟨r,rp,ball⟩:=Metric.mem_nhds_iff.mp (so.mem_nhds oc')
 let K:=S' '' Metric.closedBall (θ i) (r/2)
 let Z:=θ.source ∩ θ ⁻¹' Metric.ball (θ i) (r/2)
 have inc:K⊆N':=by
   rintro _ ⟨v,hv,rfl⟩;exact ball ((Metric.closedBall_subset_ball (half_lt_self rp)) hv)
 have kc:IsCompact K:=(isCompact_closedBall _ _).image sc
 have axes(z:E)(hz:z∈K):z 0=0∧z 1=0:=by obtain ⟨v,_,rfl⟩:=hz;simp [S',c30rTod5LiftArmScreen,eAxis]
 have phys(s:ℝ)(hs:s∈Icc (0:ℝ) 1)(z:E)(hz:z∈O)(za:0<z 0)(zb:0<z 1):g s z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z:=
    funext (fun k=>funext (fun l=>(good s hs z hz k l).2 za zb))
 obtain ⟨w,wp,stay,price⟩:=the_same_actual_physical_positive_room_and_true_stationary_tensor_under_its_discrete_boost_pay_the_even_quadratic_and_odd_linear_prices_at_every_order_uniformly_in_the_whole_original_sharp_parameter H Qe X κ (orientedStationaryTime up T) (Real.exp (κ*T)) (Real.one_lt_exp_iff.mpr (mul_pos kp tp)) N'
   (fun z hz za zb=>let h:=A.raw z (sub hz) za zb;⟨h.1.1,h.2.1⟩)
   (fun z hz=>ret z (sub hz)) g (fun s hs z hz k l=>(good s hs z hz k l).1) phys K kc inc axes
 refine ⟨A,foot,act,ret,⟨⟨N',Z,K,w,Vel,e,b,ψ,g,wp,θ.continuousOn.isOpen_inter_preimage θ.open_source Metric.isOpen_ball,⟨mem_chart_source _ _,Metric.mem_ball_self (half_pos rp)⟩,inter_subset_left,sub,kc,axes,
     (fun y hy=>⟨θ y,Metric.ball_subset_closedBall hy.2,rfl⟩),stay,actual,(fun s hs z hz k l=>(good s hs z hz k l).1),phys,?_,price⟩⟩⟩
 exact rank
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_actual_ordinary_positive_gravity_end_keeps_its_original_stationary_motion_and_real_period_on_the_identical_sharp_material_room
