import C30RSeatEndsTheSameGenuineMixedRindlerRoomOwnsItsActualErnstDeformedNormalFormAndFullCoframePricesAtOnceWithoutAddingTheOriginOrRechoosingThePhysicalTensorR3
import C30RSeatEndsTheCanonicalAngularBoundaryTracesOfTheThreeOriginalADMPotentialsAreSmoothInTheSelectedRimClockChartsOfTheSameWhollyAttainedOrPartlyMissingEnd
import C30RSeatEndsTheThreeOriginalADMAngularTraceValuesOfEveryFullyAndPartlyAttainedRindlerCapArePreservedByItsTrueStationaryAngleMotionAtEveryRealTimeEvenWhenTheCornerIsMissing
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "V₃" => (ℝ×ℝ×ℝ)
variable {M S C K I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][TopologicalSpace K]
variable {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
theorem the_genuine_mixed_R20_clock_can_use_any_fixed_physical_receiving_family_for_its_signed_Ernst_metrics_and_its_single_intrinsic_stationary_triple_of_actual_ADM_limits
 (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
 {book:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I}{i:I}
 (W:C30RTod5OneActualNormalizedInnerRimClock adm («Y»:=C) book i)
 (l:ℝ)(late:W.cut≤l)(mark:C≃ₜK)(P:StationaryFlow C)(pc:Continuous (fun z:ℝ×C=>P.eval z.1 z.2))
 (G:Ω×K→M)(κ T η:ℝ)(kp:0<κ)(tp:0<T)(ep:0<η)(period:∀y,P.eval T y=y)
 (move:∀p∈truePositiveNormalSquare η,∀s:ℝ,clockedOriginalNormalMove κ s p∈truePositiveNormalSquare η→∀y:C,
  H.flow.eval s (G (p,mark y))=G (clockedOriginalNormalMove κ s p,mark (P.eval s y)))
 (event:∀s>l,∀y:C,(N.product (0,W.chart.symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y))
 (A:∀k:K,OriginalCountedPhysicalRindlerPatch H G κ k):
 letI:ChartedSpace Ω C:=W.charted
 let Fp:=fun (z:ℝ×K)=>mark (P.eval z.1 (mark.symm z.2))
 ∃ (SB:∀k,OriginalCountedSignedSharpRindlerRoom Qe N (A k)) (U:∀k,OriginalLiteralSignedRindlerPotentialRoom N (A k))
   (tr:C→V₃),ContMDiff PC 𝓘(ℝ,V₃) ∞ tr ∧
   (∀s y,tr (P.eval s y)=tr y) ∧
   (∀y,Tendsto (fun r:ℝ=>let m:=G ((r,r),mark y);(N.electric m,N.magnetic m,N.twist m)) (𝓝[>] 0) (𝓝 (tr y))) ∧
   (∀k,∀y∈(U k).near,let q:=c30rTod5LiftArmScreen ((A k).θ y);tr (mark.symm y)=((U k).E₀ q,(U k).B₀ q,(U k).Ψ₀ q)) ∧
   Continuous Fp ∧ (∀y,Fp (0,y)=y) ∧
   ∀p∈truePositiveNormalSquare η,∀s:ℝ,(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀y,
    G ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),Fp (s,y))=H.flow.eval s (G (p,y)):=by
 classical
 letI:ChartedSpace Ω C:=W.charted
 intro Fp
 have fc:Continuous Fp:=mark.continuous.comp (pc.comp (continuous_fst.prodMk (mark.symm.continuous.comp continuous_snd)))
 have id₀(y:K):Fp (0,y)=y:=by change mark (P.eval 0 (mark.symm y))=y;rw [P.zero,mark.apply_symm_apply]
 have ret(y:K):Fp (T,y)=y:=by change mark (P.eval T (mark.symm y))=y;rw [period,mark.apply_symm_apply]
 have act(p:Ω)(hp:p∈truePositiveNormalSquare η)(s:ℝ)
    (live:(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η)(y:K):
    G ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),Fp (s,y))=H.flow.eval s (G (p,y)):=by
   have b:clockedOriginalNormalMove κ s p∈truePositiveNormalSquare η:=live
   simpa only [Fp,mark.apply_symm_apply,clockedOriginalNormalMove] using (move p hp s b (mark.symm y)).symm
 let SB:=fun k=>Classical.choice (the_true_wholly_or_partly_attained_mixed_rim_owns_its_signed_canonical_deformed_metric_and_its_entire_native_word_prices_on_one_and_the_same_physical_room H N Qe qa qb qψ G κ T η kp tp ep Fp fc id₀ ret act k (A k))
 let U:=fun k=>Classical.choice (each_room_of_the_actual_mixed_physical_component_has_one_signed_triple_of_its_three_ADM_potentials_with_all_its_uniform_sharp_quadratic_Rindler_prices H N G κ T (Real.exp (κ*T)) η kp tp rfl ep Fp fc id₀ ret act k (A k))
 obtain ⟨f,lim,owns,sc⟩:=the_three_canonical_potentials_have_one_identical_smooth_angular_trace_on_all_original_mixed_rooms_before_or_after_attainment_of_their_zero_vertex N A U
 have ti:=all_three_original_ADM_trace_functions_of_a_marked_mixed_rim_are_invariant_under_its_actual_angular_action_for_every_true_stationary_time N A U f owns η ep Fp act
 refine ⟨SB,U,f∘mark,?_,?_,fun y=>lim _,?_,fc,id₀,act⟩
 · letI:IsManifold PC ∞ C:=W.manifold
   intro y
   let k:=mark y
   let θ:=c30rTod5RindlerOnTheSameOriginalAngle mark (A k).θ
   let V:=mark ⁻¹' (A k).near
   let inner:=mark ⁻¹' (U k).near
   have vo:IsOpen V:=(A k).open_near.preimage mark.continuous
   have uo:IsOpen inner:=(U k).open_near.preimage mark.continuous
   have vy:y∈V:=(A k).center
   have uy:y∈inner:=(U k).center
   have reads:=c30rTod5_the_real_clock_zero_registration_makes_each_mixed_rindler_receiving_angle_smooth_at_every_label_it_reads
     N W.chart W.low l (W.deep.le.trans late) W.target W.smooth mark G κ (A k) event
   have hs:ContMDiffAt PC PC ∞ θ y:=reads.2.1.contMDiffAt (vo.mem_nhds vy)
   have o:IsOpen ((A k).θ '' (U k).near):=(A k).θ.isOpen_image_of_subset_source (U k).open_near (U k).θsource
   have inO:θ y∈(A k).θ '' (U k).near:=⟨mark y,uy,rfl⟩
   have fs:ContMDiffAt PC 𝓘(ℝ,V₃) ∞ (f∘(A k).θ.symm) (θ y):=((sc k).contDiffAt (o.mem_nhds inO)).contMDiffAt
   have eqv:(f∘mark:C→V₃)=ᶠ[𝓝 y] ((f∘(A k).θ.symm)∘θ):=by
     filter_upwards [uo.mem_nhds uy] with w hw
     change f (mark w)=f ((A k).θ.symm ((A k).θ (mark w)))
     rw [(A k).θ.left_inv ((U k).θsource hw)]
   exact (fs.comp y hs).congr_of_eventuallyEq eqv
 · intro s y;simpa only [Fp,Function.comp_apply,mark.symm_apply_apply] using ti s (mark y)
 · intro k y hy
   change f (mark (mark.symm y))=_
   rw [mark.apply_symm_apply];exact owns k y hy
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_mixed_R20_clock_can_use_any_fixed_physical_receiving_family_for_its_signed_Ernst_metrics_and_its_single_intrinsic_stationary_triple_of_actual_ADM_limits
