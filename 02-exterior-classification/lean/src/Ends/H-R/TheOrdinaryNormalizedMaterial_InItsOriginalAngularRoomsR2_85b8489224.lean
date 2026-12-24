import C30RSeatEndsTheOneCountedOrdinaryPositiveGravityEndHasItsOwnTrueTwoAxisGaussianWriterWithTheActualPhysicalStationaryMotionAndOriginalAngularScreenBeforeItsErnstDeformationR3
import C30RSeatEndsTheSameSignedOrdinaryPositiveGravityEndRetainsTheActualCanonicalErnstTensorAndItsDeformedNormalAndAngularBlocksInItsOwnTwoAxisGaussianRoomR2
import C30RSeatEndsTheSameGenuineSignedRindlerFieldAndItsActualPositiveStationaryTransportForceTheUniformSharpParameterPricesWithoutAnyVirtualSpacetimeOriginOrExtraAngularWitness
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


structure OriginalCountedSignedSharpOrdinaryRoom [ChartedSpace Ω C] {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)
 {τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ){J:ℝ→ℝ×C→M}{κ T:ℝ}{i:C}(A:ActualNativeGaussianFermiWriter H J κ T i) where
 O : Opens E
 near : Set C
 K : Set E
 d : ℝ
 vel : E→E
 electric : E→ℝ
 magnetic : E→ℝ
 twist : E→ℝ
 g : ℝ→Cov2
 pos : 0<d
 open_near : IsOpen near
 center : i∈near
 chart : near⊆(chartAt Ω i).source
 domain : (O:Set E)⊆A.O
 compact_foot : IsCompact K
 origin : ∀z∈K,z 0=0∧z 1=0
 cast_foot : ∀y∈near,c30rTod5LiftArmScreen ((chartAt Ω i) y)∈K
 inside : ∀z∈K,∀r∈Icc (0:ℝ) d,z+r • (eAxis 0+eAxis 1)∈O
 native : ∀z∈O,0<z 0→0<z 1→mfderiv STModel STModel (actualArmSpacetimeRead J κ i) z (vel z)=H.T ((actualArmSpacetimeRead J κ i) z) ∧
   electric z=adm.electric ((actualArmSpacetimeRead J κ i) z)∧magnetic z=adm.magnetic ((actualArmSpacetimeRead J κ i) z)∧twist z=adm.twist ((actualArmSpacetimeRead J κ i) z)
 signed : ∀s∈Icc (0:ℝ) 1,∀z∈O,∀k l:Ix4,ContDiffAt ℝ ∞ (fun p:ℝ×E=>g p.1 p.2 k l) (s,z)
 physical : ∀s∈Icc (0:ℝ) 1,∀z∈O,0<z 0→0<z 1→g s z=restMassActualNativeSpacetimeTensorPull (actualArmSpacetimeRead J κ i) (c30rGlobalSharpTensor Q s) z
 exact_zero : let x:=c30rTod5LiftArmScreen ((chartAt Ω i) i)
   let β:=physicalSharpArmAxis
   let γ:=fun u w:Ω=>chartB A.G x (c30rTod5LiftArmScreen u) (c30rTod5LiftArmScreen w)
   ∀s∈Icc (0:ℝ) 1,let l:=(1-s)/(1+s)
   let f:= -γ (β (vel x)) (β (vel x))
   let q:=1-l*f
   let u₀:=(1-f+(electric x)^2+(magnetic x)^2)/2
   let D:=(u₀+s*(1-u₀))^2+((s-1)*(twist x)/2)^2
   let L:=(D/q)^(-(2/3):ℝ)*D
   let co:=l*(2-l*f)/q^2
   0<q ∧ 0<D ∧ 0<L ∧ ∀k j:Ix4,g s x k j=
    L*((eAxis k 0*eAxis j 1+eAxis k 1*eAxis j 0)/2+
       (γ (β (eAxis k)) (β (eAxis j))-co*γ (β (vel x)) (β (eAxis k))*γ (β (vel x)) (β (eAxis j))))
 order : ∀I:List Ix4,∀k l:Ix4,
   let m:ℝ:=((actualFaceBoostExponent k+actualFaceBoostExponent l:ℤ):ℝ)
   let u:=fun (s:ℝ)=>originalMixedPhysicalCoframeWord κ m I (fun z=>g s z k l)
   ∃B≥0,∀s∈Icc (0:ℝ) 1,∀y∈K,∀r∈Icc (0:ℝ) d,let z:=y+r • (eAxis 0+eAxis 1)
    (actualGraphFaceMetricSign k*actualGraphFaceMetricSign l=1→|u s z-u s y|≤B*r^2) ∧
    (actualGraphFaceMetricSign k*actualGraphFaceMetricSign l≠1→|u s z|≤B*r)

variable [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
theorem the_actual_ordinary_positive_gravity_component_itself_has_a_fully_owned_canonical_Ernst_deformation_and_the_uniform_rindler_coframe_prices_on_every_angular_mark_of_its_same_material_collars
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:adm.electric=Qe.a)(qb:adm.magnetic=Qe.b)(qψ:adm.twist=Qe.ψ)(R:OriginalC30RSignedDegreeSection H)
 {F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Ω ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))(κ:ℝ)(kp:0<κ)
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R F c up T ch D.P u V N κ):
 letI:=ch
 let Q:=if up then H else H.horizonTimeReverse
 let J:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
 ∀i:↥c.val,∃A:ActualNativeGaussianFermiWriter H J κ T i,Nonempty (OriginalCountedSignedSharpOrdinaryRoom Qe adm A):=by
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
 refine ⟨A,⟨⟨N',Z,K,w,Vel,e,b,ψ,g,wp,θ.continuousOn.isOpen_inter_preimage θ.open_source Metric.isOpen_ball,⟨mem_chart_source _ _,Metric.mem_ball_self (half_pos rp)⟩,inter_subset_left,sub,kc,axes,
     (fun y hy=>⟨θ y,Metric.ball_subset_closedBall hy.2,rfl⟩),stay,actual,(fun s hs z hz k l=>(good s hs z hz k l).1),phys,?_,price⟩⟩⟩
 exact rank
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_ordinary_positive_gravity_component_itself_has_a_fully_owned_canonical_Ernst_deformation_and_the_uniform_rindler_coframe_prices_on_every_angular_mark_of_its_same_material_collars
