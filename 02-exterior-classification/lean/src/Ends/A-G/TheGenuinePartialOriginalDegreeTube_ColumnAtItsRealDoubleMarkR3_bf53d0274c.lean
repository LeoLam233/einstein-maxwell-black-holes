import C30RSeatEndsEveryNamedOrdinaryArmOfTheSameMixedPhysicalWriterHasAnActuallyTimelikeLogarithmicTimeColumnOnEachFiniteStripInEitherOriginalTimeOrientationR2
import C30RSeatEndsTheActualObserverNormalizedDoubleFootGivesTheFutureTimeColumnOfTheVerySameReachedMiddleMaterialFlightUniformlyOnFixedLogStrips
import C30RSeatEndsOnAnyContinuousMeasuredAngularGaugeThePositiveSideAgreementAndStationaryLogIdentityPreserveTheActualTimelikeAndFutureColumnsOfTheSameMaterialCurve
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
local notation "Ω" => RealAnglePlane
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

private theorem transferClockPrice(H:ClassificationInput (M:=M) (S:=S))(f g:ℝ→M)(s:ℝ)
 (eq:f=ᶠ[𝓝 s]g)(reg:MDifferentiableAt RModel STModel g s):
 MDifferentiableAt RModel STModel f s ∧
 (H.g (g s) (velocity g s) (velocity g s)<0→H.g (f s) (velocity f s) (velocity f s)<0) ∧
 (FutureTimelike H.g H.timeDirection (g s) (velocity g s)→FutureTimelike H.g H.timeDirection (f s) (velocity f s)):=by
 have vel:velocity f s=velocity g s:=congrArg (fun L:ℝ→L[ℝ]SpaceTimeModel=>L 1) (eq.mfderiv_eq (I:=RModel) (I':=STModel))
 exact ⟨reg.congr_of_eventuallyEq eq,fun n=>by rw [eq.self_of_nhds,vel];exact n,fun n=>by rw [eq.self_of_nhds,vel];exact n⟩

theorem the_true_logarithm_on_a_partially_missing_original_component_with_its_two_named_ordinary_arms_is_timelike_on_the_whole_material_body_and_future_at_its_actual_double_label
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (c:edgeComponents R.sectionSet)[ChartedSpace Ω ↥c.val](P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel))
 (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(T a:ℝ)(F:StationaryFlow ↥c.val)(G:Ω×↥c.val→M)(κ d:ℝ)(kp:0<κ)(dp:0<d)
 (move:∀s:ℝ,∀n∈truePositiveNormalSquare d,clockedOriginalNormalMove κ s n∈truePositiveNormalSquare d→∀y,
        H.flow.eval s (G (n,y))=G (clockedOriginalNormalMove κ s n,F.eval s y))
 (pack:OriginalMeasuredPartialSectorReaders R c P k U b B T a F G)
 (anchor:↥c.val)(old:∀s:Bool,anchor.val.val.point∉(if s then H.Hplus else H.Hminus)):
 let C:=↥c.val
 let J:=fun z:ℝ×ℝ×C=>H.flow.eval z.2.1 (G ((z.1,z.1),F.eval (-z.2.1) z.2.2))
 let cur:=fun (r:ℝ)(y:C)(t:ℝ)=>J (r,t,y)
 (∀y:C,∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→let p:=cur z.1 z.2;H.g (p 0) (velocity p 0) (velocity p 0)<0) ∧
 (∀ᶠ z:ℝ×C in 𝓝 (0,anchor),0<z.1→let p:=cur z.1 z.2;FutureTimelike H.g H.timeDirection (p 0) (velocity p 0)):=by
 classical
 intro C J cur
 obtain ⟨A,V,W,h,body,sides,wo,wu,cover,hp,kc,kr,legs,Ur,write,arms,f,w,ws,views,idG⟩:=pack
 let iv:=fun y:C=>y.val
 let mid:=partialMaterialMiddleFlight R c U b B h
 let θ:=fun y:C=> -w y
 have tc:Continuous θ:=ws.continuous.neg
 obtain ⟨_,identity⟩:=the_actual_clocked_zero_time_reference_and_the_gauged_normal_writer_are_the_identical_spacetime_map_near_each_positive_zero_time_point H F G f w κ d idG move
 let cone:=fun (y:C)(z:ℝ×C)=>(- (|θ y|+1)≤θ z.2 ∧ θ z.2≤|θ y|+1)
 have window(y:C):∀ᶠ z:ℝ×C in 𝓝 (0,y),cone y z:=by
   have bounds:θ y∈Ioo (-(|θ y|+1)) (|θ y|+1):=⟨by linarith [neg_abs_le (θ y)],by linarith [le_abs_self (θ y)]⟩
   exact ((tc.comp continuous_snd).continuousAt.eventually (isOpen_Ioo.mem_nhds bounds)).mono (fun _ hz=>⟨hz.1.le,hz.2.le⟩)
 have small(y:C):∀ᶠ z:ℝ×C in 𝓝 (0,y),z.1<d:=continuous_fst.continuousAt.eventually (Iio_mem_nhds dp)
 have logPrice(r:ℝ)(y:C)(pos:0<r)(lo:r<d)(sm:MDifferentiableAt RModel STModel (trueMaterialRadialLogCurve f r y) (θ y)):=
   an_actual_positive_stationary_rate_transports_the_true_normal_log_velocity_and_its_future_sign_from_the_identical_unweighted_physical_curve H J f w κ kp r y (identity r ⟨pos,lo⟩ y) sm
 have arm(s:Bool)(y:C)(hy:y∈A s):
    ∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→let p:=cur z.1 z.2;H.g (p 0) (velocity p 0) (velocity p 0)<0:=by
   obtain ⟨vo,correct,vc,inv,reg⟩:=arms s
   have vy:y.val∈V s:=(sides s).2 (subset_closure hy)
   let i:↥(V s):=⟨y.val,vy⟩
   let lift:=originalMaterialOpenLift iv (V s) i
   let key:OriginalMixedNormalPatchIndex V:=some ⟨s,i⟩
   have vu:i∈Ur s i:=by
     obtain ⟨_,_,_,_,_,_,_,_,_,rm,_,_⟩:=each_named_registered_physical_arm_carries_the_true_smooth_cut_and_the_positive_four_dimensional_inverse_of_the_identical_corrected_event_writer R P k U b s (V s) inv T a B h _ (Ur s) (write s) reg
     exact (rm i).2
   have room:y∈originalMixedNormalPatchRoom iv A W V Ur key:=by
     refine ⟨hy,?_⟩
     change lift y∈Ur s i
     have hv:lift y=i:=originalMaterialOpenLift_val iv (V s) i y vy
     rw [hv];exact vu
   let g:=originalMixedNormalPatchEvent iv V write mid key
   have eq:=the_two_actual_normal_writers_which_agree_on_the_positive_quadrant_have_the_same_physical_curve_germ_at_each_positive_radius_along_a_continuous_real_angle_gauge f g y θ (tc.continuousAt) (views key y room)
   have toL:Tendsto (fun z:ℝ×C=>(z.1,lift z.2)) (𝓝 (0,y)) (𝓝 (0,i)):=
     continuousAt_fst.tendsto.prodMk_nhds ((originalMaterialOpenLift_tendsto iv continuous_subtype_val (V s) vo i y vy).comp continuousAt_snd.tendsto)
   have price:=each_true_corrected_original_arm_has_a_physically_timelike_logarithmic_column_for_its_actual_writer_at_every_original_angle_and_both_time_signs R P k U b s (V s) inv T a B h _ (Ur s) (write s) reg i (|θ y|+1)
   filter_upwards [eq,toL.eventually price,window y,small y] with z e p rz dz
   intro pos pr
   obtain ⟨sm,sq⟩:=p pos (θ z.2) rz
   have sub:=transferClockPrice H (trueMaterialRadialLogCurve f z.1 z.2) (trueMaterialRadialLogCurve g z.1 z.2) (θ z.2) (e pos) (sm.mdifferentiableAt (by simp))
   exact (logPrice z.1 z.2 pos dz sub.1).2.2.1 (sub.2.1 sq)
 have middle(y:C)(hy:y∈W):∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→let p:=cur z.1 z.2;FutureTimelike H.g H.timeDirection (p 0) (velocity p 0):=by
   have eq:=the_two_actual_normal_writers_which_agree_on_the_positive_quadrant_have_the_same_physical_curve_germ_at_each_positive_radius_along_a_continuous_real_angle_gauge f mid y θ (tc.continuousAt) (views none y hy)
   obtain ⟨δ,pδ,actual⟩:=the_actual_material_normal_of_the_same_reached_angle_gives_its_true_four_velocity_future_timelike_on_every_finite_original_log_strip_uniformly_on_the_compact_regional_body H body kc B h legs (-(|θ y|+1)) (|θ y|+1)
   have rad:∀ᶠ z:ℝ×C in 𝓝 (0,y),z.1<δ:=continuous_fst.continuousAt.eventually (Iio_mem_nhds pδ)
   filter_upwards [eq,rad,continuous_snd.continuousAt.eventually (wo.mem_nhds hy),window y,small y] with z e zδ zy rz dz
   intro pos p
   have uy:z.2.val∈U:=wu (subset_closure zy)
   let m:=b ⟨z.2.val,uy⟩
   have inside:m∈body:=(kr m).mpr ⟨z.2,subset_closure zy,uy,rfl⟩
   obtain ⟨_,_,sm,good⟩:=actual z.1 ⟨pos,zδ⟩ m inside (θ z.2) rz
   let phase:=originalCornerNormalPhase (fun x:H.originalPhysicalSeparatedDoubleSurface=>x.val.point)
       (fun x=>(B x).gaugedOutgoing (h x)) (fun x=>(B x).gaugedIncoming (h x))
   let X:=fun s:ℝ=>H.actualExpBase (phase m (z.1*Real.exp s) (z.1*Real.exp (-s)))
   have rep:trueMaterialRadialLogCurve mid z.1 z.2=X:=by
     funext s
     change partialMaterialMiddleFlight R c U b B h ((z.1*Real.exp s,z.1*Real.exp (-s)),z.2)=_
     rw [partialMaterialMiddleFlight,dif_pos uy]
     rfl
   have orig:trueMaterialRadialLogCurve f z.1 z.2=ᶠ[𝓝 (θ z.2)]X:=(e pos).trans (Eventually.of_forall (congrFun rep))
   have pulled:=transferClockPrice H _ X (θ z.2) orig sm
   exact (logPrice z.1 z.2 pos dz pulled.1).2.2.2 (pulled.2.2 good)
 constructor
 · intro y
   rcases cover (mem_univ y) with plus|minus|material
   · exact arm true y plus
   · exact arm false y minus
   · exact (middle y material).mono (fun z hz pos=>(hz pos).1)
 · have no(s:Bool)(a:anchor∈A s):False:=old s ((arms s).2.1 anchor.val ((sides s).2 (subset_closure a)))
   rcases cover (mem_univ anchor) with a|a|m
   · exact (no true a).elim
   · exact (no false a).elim
   · exact middle anchor m
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_logarithm_on_a_partially_missing_original_component_with_its_two_named_ordinary_arms_is_timelike_on_the_whole_material_body_and_future_at_its_actual_double_label
