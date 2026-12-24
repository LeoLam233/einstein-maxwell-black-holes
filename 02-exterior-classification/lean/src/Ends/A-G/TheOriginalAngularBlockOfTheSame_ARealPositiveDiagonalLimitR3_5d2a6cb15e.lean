import C30RTod5TheOriginalOrdinaryGaussianFootScreenIsExactlyTheSameMeasuredAngularGramThatEntersItsPhysicalRindlerCapR4
import C30RSeatEndsTheLiteralPhysicalPullbackThroughThePositiveLogQuadrantHasTheFourActualNullAndAngularColumnsOnItsOriginalSpacetimeMapR4
import C30RSeatEndsTheActualPositiveOrdinaryClosedSwitchHasItsTrueGaussianSpacetimeReadingOnAnOpenFourGermAtBothEndpointsInTheTwoUnequalRatiosAndBothPhysicalTimeOrientationsR2
import C30RSeatEndsThePositiveRatioBlowupInTheSameActualSignedMixedSwitchReadsItsOriginalPhysicalFourEventWithTheMovingAngleAndEveryGlobalStationaryTranslateR2
import C30RSeatEndsBothKindsOfTheOriginalMixedRindlerEndPayTheUniformFirstDerivativeErrorOfTheirActualNonlinearADMSwitchAgainstTheParameterizedCapAtItsMovingPhysicalAngleBeforeAnyGlobalCoreBoundR6
import C30RSeatEndsTheOneActualInstalledRawSwitchFieldReadsItsTrueTerminalMetricAndFirstJetUnderAnyGenuineSpacetimeReparametrizationOnItsWholePositiveOverlap
import C30RSeatEndsEveryNonsingularPhysicalTerminalPullbackReadsTheTrueClockAndTheSameCanonicalErnstMetricOnAllRealStationaryTranslatesR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ContinuousLinearMap Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance WedgeEdge ClassificationInput Matrix Metric
open scoped Matrix.Norms.Elementwise BigOperators
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V₃" => (ℝ×ℝ×ℝ)

theorem the_true_angular_four_tensor_slots_of_an_actual_completed_ordinary_Gaussian_room_at_its_native_center_are_exactly_the_same_original_screen_installed_in_the_cap
 {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
 {H:ClassificationInput (M:=M) (S:=S)}(V:ℝ×C→M)(J:ℝ→ℝ×C→M)
 (κ T ret δ:ℝ)(kp:0<κ)(tp:0<T)(dp:0<δ)(i:C)(A:ActualNativeGaussianFermiWriter H J κ T i)
 (Xcap:C30RTod5FixedNativePhysicalTerminalCapAngles C)(γeq:Xcap.γ=c30rTod5MeasuredOrdinaryAxisAngularScreen H V)
 (zero:∀w,J 0 w=V w)(vs:ContMDiff (RModel.prod 𝓘(ℝ,Ω)) STModel ∞ V)
 (O:Set Ω)(op:IsOpen O)(ic:(chartAt Ω i) i∈O)(sub:O⊆(chartAt Ω i).target)
 (arm:OriginalMetricAndFieldOfOneMaterialPeriodicGaussianArm H (fun q:ℝ×ℝ×Ω=>J q.1 (q.2.1,(chartAt Ω i).symm q.2.2)) κ T ret δ O)
 (jets:ActualNormalizedElectrovacGaussianJetsOnTheSameNativeAngle H (fun q:ℝ×ℝ×Ω=>J q.1 (q.2.1,(chartAt Ω i).symm q.2.2)) κ δ O):
 let θ:=chartAt Ω i
 let γ:=c30rTod5LiteralAngularGramWrittenIn Xcap.γ θ
 ∀k l:Fin 2,A.G (nativeArmOriginalCenter i) k.succ.succ l.succ.succ=(c30rTod5NormalizedMixedRindlerFourMatrix κ (γ (θ i))) k.succ.succ l.succ.succ:=by
 intro θ γ k l
 let X:=fun q:ℝ×ℝ×Ω=>J q.1 (q.2.1,θ.symm q.2.2)
 let K:=actualSingleNullCollarRead
 let Y:=X∘K
 let g:=restMassActualNativeSpacetimeTensorPull Y H.g
 let G:=c30rTod5NormalizedMixedRindlerFourMatrix κ (γ (θ i))
 let ca:=k.succ.succ
 let cb:=l.succ.succ
 let Ψ:=gncActualLogQuadrant κ
 have reads:Y∘Ψ=actualArmSpacetimeRead J κ i:=by
    funext u
    have h:K (Ψ u)=(κ*u 0*u 1/2,Real.log (u 0)/κ,(u 2,u 3)):=by
      ext <;>simp [K,Ψ,actualSingleNullCollarRead,gncActualLogQuadrant,axisRead,eAxis]
    change X (K (Ψ u))=_;rw [h];rfl
 let jac:=fun (a:Fin 2)=>eAxis a.succ.succ
 have tangent(r:E)(a:Fin 2):actualWrittenABVelocity κ r (jac a)=jac a:=by
    fin_cases a <;> simp [jac,actualWrittenABVelocity,axisRead,eAxis]
 obtain ⟨d,dd,_,err⟩:=c30rTod5_each_true_positive_gaussian_angular_room_pays_the_native_gram_with_its_actual_period_step_and_independent_time_sign H X κ T ret 1 δ kp tp dp (by norm_num) O op (θ i) ic arm
 have foot:=c30rTod5_the_same_actual_ordinary_gaussian_screen_reads_both_original_tangent_axes_of_its_measured_fixed_cap V J zero vs Xcap γeq i κ T ret δ dp O sub arm jets
 let q:=fun r:ℝ=>c30rTod5CanonicalTravelSlots.symm (r,r,θ i)
 have qc:Continuous q:=c30rTod5CanonicalTravelSlots.symm.continuous.comp (continuous_id.prodMk (continuous_id.prodMk continuous_const))
 have q0:q 0=nativeArmOriginalCenter i:=by
    apply c30rTod5CanonicalTravelSlots.injective
    change c30rTod5CanonicalTravelSlots (c30rTod5CanonicalTravelSlots.symm _) = _
    rw [c30rTod5CanonicalTravelSlots.apply_symm_apply]
    change ((0:ℝ),0,θ i) = ((nativeArmOriginalCenter i) 0,(nativeArmOriginalCenter i) 1,(nativeArmOriginalCenter i) 2,(nativeArmOriginalCenter i) 3)
    ext <;>simp [θ,nativeArmOriginalCenter,eAxis]
 have pt:Tendsto q (𝓝[>] (0:ℝ)) (𝓝 (nativeArmOriginalCenter i)):=by
    rw [←q0];exact qc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 have first:Tendsto (fun r:ℝ=>A.G (q r) ca cb) (𝓝[>] (0:ℝ)) (𝓝 (A.G (nativeArmOriginalCenter i) ca cb)):=
    ((A.differentiable ca cb).1.continuousOn.continuousAt (A.O.isOpen.mem_nhds A.center)).tendsto.comp pt
 have second:Tendsto (fun r:ℝ=>A.G (q r) ca cb) (𝓝[>] (0:ℝ)) (𝓝 (G ca cb)):=by
   apply Metric.tendsto_nhds.mpr
   intro α ha
   obtain ⟨η,ηp,price⟩:=err α ha
   have hh:∀ᶠ r in 𝓝[>] (0:ℝ),r<η:=mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ηp)
   have rs:Continuous (fun r:ℝ=>κ*r*r/2):=by fun_prop
   have sm:∀ᶠ r in 𝓝[>] (0:ℝ),κ*r*r/2<δ:=mem_nhdsWithin_of_mem_nhds (rs.continuousAt (gt_mem_nhds (by simpa using dp:κ*(0:ℝ)*0/2<δ)))
   filter_upwards [pt (A.O.isOpen.mem_nhds A.center),hh,sm,self_mem_nhdsWithin] with r ro small rd rp
   have plus:0<r:=rp
   have val:c30rTod5CanonicalTravelSlots (q r)=(r,r,θ i):=c30rTod5CanonicalTravelSlots.apply_symm_apply _
   have a:(q r) 0=r:=congrArg Prod.fst val
   have b:(q r) 1=r:=congrArg (fun z:ℝ×ℝ×Ω=>z.2.1) val
   have c:((q r) 2,(q r) 3)=θ i:=congrArg (fun z:ℝ×ℝ×Ω=>z.2.2) val
   let z:=Ψ (q r)
   have readK:K z=(κ*r*r/2,Real.log r/κ,θ i):=by
     have h:K z=(κ*(q r) 0*(q r) 1/2,Real.log ((q r) 0)/κ,((q r) 2,(q r) 3)):=by
       ext <;>simp [z,K,Ψ,actualSingleNullCollarRead,gncActualLogQuadrant,axisRead,eAxis]
     rw [h,a,b,c]
   have ang:(K z).2.2=θ i:=congrArg (fun v:ℝ×ℝ×Ω=>v.2.2) readK
   have radial:axisRead 1 z=κ*r*r/2:=congrArg Prod.fst readK
   have good:axisRead 1 z∈Ioo (0:ℝ) δ:=radial.symm ▸ And.intro (by positivity) rd
   have inner:z∈K ⁻¹' (Ioo (-δ) δ ×ˢ ((univ:Set ℝ)×ˢO)):=by rw [Set.mem_preimage,readK];exact ⟨⟨(neg_lt_zero.mpr dp).trans (by positivity),rd⟩,mem_univ _,ic⟩
   have ys:ContMDiffAt STModel STModel ∞ Y z:=(arm.1.2.2.2.1 z inner).1.1
   have read: A.G (q r) ca cb=g z ca cb:=by
      rw [(A.raw (q r) ro (a.symm ▸ plus) (b.symm ▸ plus)).2.2.1,←reads]
      have read:=the_two_tensor_read_through_the_actual_positive_exponential_logchart_is_the_native_Gaussian_tensor_on_its_literal_velocity_columns Y H.g κ kp.ne' (q r) (a.symm ▸ plus) ys ca cb
      rw [read,tangent (q r) k,tangent (q r) l,chartB_axes]
   let M₀:=positiveGaussianCoframeWriters κ r
   have mat:(c30rTod5SignedNativeGaussianGram 1 (M₀.transpose*g z*M₀)) ca cb=g z ca cb:=by
      fin_cases k <;>fin_cases l <;>simp [ca,cb,c30rTod5SignedNativeGaussianGram,M₀,positiveGaussianCoframeWriters,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four]
   have as':(K z).2.2∈O:=ang.symm ▸ ic
   have h:=price z r ⟨plus,small⟩ (by rw [radial,pow_two];ring) (ang.symm ▸ Metric.mem_ball_self dd)
   have eq:=foot z good as'
   let atFoot:=g (gncActualRadialFoot z)
   change dist (c30rTod5SignedNativeGaussianGram 1 (M₀.transpose*g z*M₀)) (positiveGaussianCoframeFoot κ (atFoot 2 2) (atFoot 2 3) (atFoot 3 3))<α at h
   change positiveGaussianCoframeFoot κ (atFoot 2 2) (atFoot 2 3) (atFoot 3 3)=c30rTod5NormalizedMixedRindlerFourMatrix κ (γ (K z).2.2) at eq
   rw [eq,ang] at h
   rw [read,←mat]
   change dist _ ((c30rTod5NormalizedMixedRindlerFourMatrix κ (γ (θ i))) ca cb)<α
   rw [dist_eq_norm] at h ⊢
   exact ((Matrix.norm_le_iff (norm_nonneg _)).mp le_rfl ca cb).trans_lt h
 exact tendsto_nhds_unique first second
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_angular_four_tensor_slots_of_an_actual_completed_ordinary_Gaussian_room_at_its_native_center_are_exactly_the_same_original_screen_installed_in_the_cap
