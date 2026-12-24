import C30RTod5TheActualChargedExtremeLaunchSuppliesTheSamePositiveBarrierAndCurvatureToleranceOnEveryTrulyMeasuredPhysicalCutR2
import C30RSeatEndsTheTrueChargedGaussianLaunchGivesItsActualCompactSafeDiagonalSwitchJetOverEveryUnboundedTimeLineOfItsPhysicalParameterAndRatioAnnulusR5
import C30RSeatEndsTheTrueOriginalExtremeCorotatingWriterHasOneUniformPhysicalTimelikeLineWithItsExactMovingAngularLegOnEveryCompactRangeOfPositiveRatiosAtAllTimesAndAllErnstParametersR5
import C30RTod5OneTrueStationaryQuotientJetControlsTheWholePhysicalTimeCylinderAndItsJointParameterWordPerturbationsR2
import C30RTod5OneTrueCompactPhysicalMatrixFamilyPaysItsUniformDeterminantAndDualTimeMarginsToEveryNearbyActualSharpWriter
open Set Function Filter Topology
open scoped Topology Manifold ContDiff Matrix BigOperators Matrix.Norms.Elementwise
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.Tod3.ChartCovariance EMClassification.Tod3.StationaryPrimitive ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge Tod3.StationaryRicci
open MeasureTheory Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
variable [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

set_option maxHeartbeats 0 in

theorem c30rTod5_the_same_charged_corotating_gaussian_metric_and_actual_three_zero_traces_pay_the_extreme_raw_clock_and_full_two_jet_before_any_parameter_scale_or_graph_is_chosen
 {H:ClassificationInput (M:=M) (S:=S)}[T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 {time:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H time)(Qe:ActualNormalizedErnstPotentials H)
 (aeq:adm.electric=Qe.a)(beq:adm.magnetic=Qe.b)(teq:adm.twist=Qe.ψ)
 (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)
 (period:∃a>0,∀y∈c.val,P a y=y)
 (T:ℝ)(tp:0<T)(D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace Y ↥c.val)
 (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
 (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
 (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z):
 letI:=ch
 letI : IsManifold PC ∞ ↥c.val := model.2.1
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

 ∀(J₀:ℝ→↥c.val→M)(horizon:↥c.val→V₃),
 (∀ᶠ s:ℝ in atTop,∀y,J₀ s y=j (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))→
 (∀y,Tendsto (fun s:ℝ=>let m:=J₀ s y;(adm.electric m,adm.magnetic m,adm.twist m)) atTop (𝓝 (horizon y)))→

 ∀ (i:↥c.val)(K:Set (ℝ×Y)),IsCompact K→K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Y i i) (A i).d→
 let π:E→L[ℝ]ℝ×Y:=(axisRead 1).prod chargedGaussianAngleProjection
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let G:=fun ε s=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s)
 ∃η>0,∃ν>0,∃l>0,∃m>0,∃C≥0,
  ∀ε∈Ioo (0:ℝ) η,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,
   let w:=chargedNativePhysicalDriftVector (A i).A (Γ∘(chartAt Y i).symm) (chargedGaussianAngleProjection z)
   let v:=originalSharpExtremeTimeMinusDriftTangent (axisRead 1 z) w
   let k:=mfderiv NativeSpaceTimeModel STModel (X ε) z v
   (G ε s z).det≤ -ν ∧ ((G ε s z)⁻¹) 0 0≤ -l ∧
   c30rGlobalSharpTensor Qe s (X ε z) k k≤ -m ∧
   ∀a b:Ix4,ContDiffAt ℝ ∞ (fun q=>G ε s q a b) z ∧
     ∀n:ℕ,n≤2→‖iteratedFDeriv ℝ n (fun q=>G ε s q a b) z‖≤C:=by
 classical
 letI:ChartedSpace Y ↥c.val:=ch
 letI:IsManifold PC ∞ ↥c.val:=model.2.1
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
 intro Q j A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static J₀ horizon clocked trace
 let Jactual:=fun (s:ℝ)(y:↥c.val)=>j (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s))
 have transfer(y:↥c.val):Tendsto (fun s:ℝ=>let m:=Jactual s y;(adm.electric m,adm.magnetic m,adm.twist m)) atTop (𝓝 (horizon y)):=by
   apply (trace y).congr'
   filter_upwards [clocked] with s hs
   rw [hs y]
 obtain ⟨hs,_,potI,words⟩:=the_original_full_field_word_remainders_on_the_genuine_extreme_end_use_the_actual_ADM_potential_trace_of_this_same_cut_clocks_positive_zero_events_on_every_real_angular_room adm Qe aeq beq teq R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static Jactual horizon (fun _ _=>rfl) transfer
 have ps:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>D.P.eval z.1 z.2):=model.2.2.2.2.2.2.2.2.1
 have clock:ContMDiff RModel RModel ∞ (orientedStationaryTime up):=by
   cases up
   · exact contMDiff_id.neg
   · exact contMDiff_id
 have oriented:ContMDiff (RModel.prod PC) PC ∞ (fun z:ℝ×↥c.val=>D.P.eval (orientedStationaryTime up z.1) z.2):=
   ps.comp ((clock.comp contMDiff_fst).prodMk contMDiff_snd)
 have zero:∀y,D.P.eval (orientedStationaryTime up 0) y=y:=by
   intro y;cases up <;>simpa [orientedStationaryTime] using D.P.zero y

 intro i K Kc KU π X G
 let U:=Ioi (0:ℝ)×ˢMetric.ball (chartAt Y i i) (A i).d
 let S₀:=Icc (0:ℝ) 1
 let H₀:ℝ×(ℝ×Y)→Matrix Ix4 Ix4 ℝ:=fun w=>originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up i w.1
   (originalChargedNativePhaseVector (0,w.2.1,w.2.2))
 have modelPrice(s:ℝ)(hS:s∈S₀)(q:ℝ×Y)(hq:q∈U):=
    the_same_genuine_charged_gaussian_launch_gives_a_jointly_smooth_safe_Ernst_switch_matrix_at_every_physical_ratio_whose_four_dimensional_reader_is_independent_of_all_stationary_time
      A owns Γ gs gp pde D.P.eval up oriented zero horizon hs i s q.1 q.2 hq.1 hS hq.2
 have Msm(s:ℝ)(ss:s∈S₀)(q:ℝ×Y)(qu:q∈U):ContDiffAt ℝ ∞ H₀ (s,q):=(modelPrice s ss q qu).1
 have Mread(s:ℝ)(ss:s∈S₀)(z:E)(hz:z∈π ⁻¹' K):
   originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up i s z=H₀ (s,π z):=
   (modelPrice s ss (π z) (KU hz)).2.2.2 s z
 let BK:=H₀ '' (S₀×ˢK)
 have bK:IsCompact BK:=(isCompact_Icc.prod Kc).image_of_continuousOn (fun q hq=>
   (Msm q.1 hq.1 q.2 (KU hq.2)).continuousAt.continuousWithinAt)
 have before:∀x∈BK,x.det<0 ∧ (x⁻¹) 0 0<0:=by
   rintro _ ⟨⟨s,y⟩,sy,rfl⟩
   exact ⟨(modelPrice s sy.1 y (KU sy.2)).2.1,(modelPrice s sy.1 y (KU sy.2)).2.2.1⟩
 obtain ⟨d,dp,ν,νp,l,lp,near⟩:=c30rTod5_every_nearby_true_matrix_of_a_single_compact_physical_family_keeps_one_det_and_inverse_time_reserve BK bK before
 obtain ⟨δ,δp,rawWord⟩:=words i K Kc KU
 have close(a b:Ix4):∃B≥0,∀ε∈Ioo (0:ℝ) δ,∀s∈S₀,∀z∈π ⁻¹' K,
    |(G ε s z) a b-(H₀ (s,π z)) a b|≤B*ε:=by
   obtain ⟨C,C0,hr⟩:=rawWord a b []
   refine ⟨C,C0,fun ε he s ss z hz=>?_⟩
   have h: |(G ε s z) a b-(originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up i s z) a b|≤C*ε:=
     (hr ε he s ss z hz).1
   rw [Mread s ss z hz] at h
   exact h
 choose C₁ cp₁ c₁ using close
 let A₁:=∑a:Ix4,∑b:Ix4,C₁ a b
 have A₁0:0≤A₁:=Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun b _=>cp₁ a b))
 have Ctot(a b:Ix4):C₁ a b≤A₁:=(Finset.single_le_sum (fun b' _=>cp₁ a b') (Finset.mem_univ b)).trans
    (Finset.single_le_sum (fun a' _=>Finset.sum_nonneg (fun b' _=>cp₁ a' b')) (Finset.mem_univ a))
 have core(a b:Ix4):∃B≥0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,∀n:ℕ,n≤2→
    ‖iteratedFDeriv ℝ n (fun q=>G ε s q a b) z‖≤B:=by
   apply c30rTod5_the_original_physical_time_cylinder_and_its_same_joint_parameter_reference_pay_one_full_two_jet_bound π S₀ U K
     (isOpen_Ioi.prod Metric.isOpen_ball) isCompact_Icc Kc KU (fun q=>H₀ q a b) (fun ε s q=>G ε s q a b) δ
   · intro s ss y yu
     exact contDiffAt_pi.mp (contDiffAt_pi.mp (Msm s ss y yu) a) b
   · obtain ⟨_,_,h⟩:=rawWord a b []
     exact fun ε he s ss z hz=>(h ε he s ss z hz).2.1
   · intro I
     obtain ⟨C,C0,h⟩:=rawWord a b I
     have eq(s:ℝ)(ss:s∈S₀): (fun x=>originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up i s x a b)=
         (fun x=>H₀ (s,π x) a b):=by
       have q: ((1:ℝ),(chartAt Y i) i)∈U:=by
         change (0:ℝ)<1 ∧ (chartAt Y i) i∈Metric.ball (chartAt Y i i) (A i).d
         exact ⟨zero_lt_one,Metric.mem_ball_self (A i).positive.2⟩
       exact funext (fun w=>congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M a b)
         ((modelPrice s ss _ q).2.2.2 s w))
     refine ⟨C,C0,fun ε he s ss z hz=>?_⟩
     rw [←eq s ss]
     exact (h ε he s ss z hz).1
 choose C₂ cp₂ c₂ using core
 let B₂:=∑a:Ix4,∑b:Ix4,C₂ a b
 have bp₂:0≤B₂:=Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun b _=>cp₂ a b))
 have Ctot'(a b:Ix4):C₂ a b≤B₂:=(Finset.single_le_sum (fun b' _=>cp₂ a b') (Finset.mem_univ b)).trans
    (Finset.single_le_sum (fun a' _=>Finset.sum_nonneg (fun b' _=>cp₂ a' b')) (Finset.mem_univ a))
 obtain ⟨_,_,m,mp,δt,δtp,timelike⟩:=the_complete_Ernst_family_on_the_same_actual_degenerate_end_possesses_the_uniformly_timelike_genuine_time_minus_radial_ratio_times_angular_drift_line_and_its_full_metric_price_on_every_compact_positive_ratio_angular_launch
   Qe A owns Γ gs gp pde D.P.eval up oriented zero horizon hs Φ i K Kc KU
   (fun K' kc incl=>by
      obtain ⟨d₁,d₁p,h⟩:=words i K' kc incl
      refine ⟨d₁,d₁p,fun a b I=>?_⟩
      obtain ⟨C,C0,hr⟩:=h a b I
      exact ⟨C,C0,fun ε he s ss z hz=>(hr ε he s ss z hz).1⟩)
 let η:=min δ (min δt (d/(1+A₁)))
 have dh:0<d/(1+A₁):=div_pos dp (by linarith only [A₁0])
 refine ⟨η,lt_min δp (lt_min δtp dh),ν,νp,l,lp,m,mp,B₂,bp₂,?_⟩
 intro ε he s ss z hz w v k
 have hε:ε∈Ioo (0:ℝ) δ:=⟨he.1,he.2.trans_le (min_le_left _ _)⟩
 have ht:ε∈Ioo (0:ℝ) δt:=⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
 have hd:ε<d/(1+A₁):=he.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
 have priced:A₁*ε≤d:=by
   have e:= (lt_div_iff₀ (by linarith only [A₁0] : 0<1+A₁)).mp hd
   nlinarith only [e,he.1]
 have closeM:dist (G ε s z) (H₀ (s,π z))≤d:=by
   rw [dist_eq_norm]
   refine ((Matrix.norm_le_iff (mul_nonneg A₁0 he.1.le)).mpr (fun a b=>?_)).trans priced
   change |(G ε s z) a b-(H₀ (s,π z)) a b|≤A₁*ε
   exact (c₁ a b ε hε s ss z hz).trans (mul_le_mul_of_nonneg_right (Ctot a b) he.1.le)
 obtain ⟨dn,ln⟩:=near _ (mem_image_of_mem _ (show (s,π z)∈S₀×ˢK from ⟨ss,hz⟩)) _ closeM
 have rep:originalChargedNativePhaseVector (axisRead 0 z,axisRead 1 z,chargedGaussianAngleProjection z)=z:=by
   have b:∀p:ℝ×ℝ×Y,(c30rTod5CanonicalTravelSlots.symm p:E)=originalChargedNativePhaseVector p:=by
     intro p
     apply PiLp.ext
     intro i
     fin_cases i <;> simp [c30rTod5CanonicalTravelSlots,originalChargedNativePhaseVector,chargedGaussianAngleInjection,eAxis] <;> rfl
   rw [←b]
   exact c30rTod5CanonicalTravelSlots.symm_apply_apply z
 have neg:= (timelike ε ht s ss (axisRead 0 z) (π z) hz).2.2.1
 rw [show originalChargedNativePhaseVector (axisRead 0 z,(π z).1,(π z).2)=z from rep] at neg
 refine ⟨dn,ln,neg,?_⟩
 intro a b
 obtain ⟨_,_,h⟩:=rawWord a b []
 exact ⟨(h ε hε s ss z hz).2.1,fun n hn=>(c₂ a b ε hε s ss z hz n hn).trans (Ctot' a b)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_same_charged_corotating_gaussian_metric_and_actual_three_zero_traces_pay_the_extreme_raw_clock_and_full_two_jet_before_any_parameter_scale_or_graph_is_chosen
