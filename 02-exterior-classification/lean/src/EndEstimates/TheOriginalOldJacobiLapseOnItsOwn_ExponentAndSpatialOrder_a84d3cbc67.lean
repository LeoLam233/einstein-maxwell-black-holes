import C30RTod6EachActualChargedGaussianPaysItsWholeStationaryAndErnstAmbientBookOnOneOriginalFixedAlphaRoomForBothActualSections
import C30RTod6TheActualOldJacobiLapseReadsItsOwnSquaredNativeConormalOnTheVerySameUncutPhysicalEndRoof
import C30RTod6TheTrueMeasuredPositiveLapseOnTheSameOriginalChargedGraphKeepsEverySubcriticalSpatialJetOfItsGenuineStationaryConormal
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric TopologicalSpace C30RSeatEnds WedgeEdge
open ClassificationInput Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.RestHarmonic
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.StationaryTransform
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V₃" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₃" => (RModel.prod I₂)
universe uM uS uFill
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  [TopologicalSpace S][ChartedSpace V₃ S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

private def actualFixedRatioThreeOB : V₃ ≃L[ℝ] ℝ×Ω :=
  (show V₃ ≃ₗ[ℝ] ℝ×Ω from
   {toFun:=fun x=>(x 0,(x 1,x 2))
    invFun:=fun y=>WithLp.toLp 2 ![y.1,y.2.1,y.2.2]
    left_inv:=by intro x;apply PiLp.ext;intro i;fin_cases i <;> rfl
    right_inv:=by rintro ⟨a,b,c⟩;rfl
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl}).toContinuousLinearEquiv

private theorem sameActualFixedRoofSmoothOB
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
 (a:OpenPartialHomeomorph C Ω)(h:ℝ×C→ℝ)(b:ℝ)
 (ks:ContMDiffOn I₂ I₂ ∞ a.symm a.target)(hs:ContMDiffOn (RModel.prod I₂) RModel ∞ h (Ioi b×ˢ(univ:Set C)))
 (K:Set V₃)(ep:ℝ)(pos:0<ep)(inBox:∀x∈K,0<x 0 ∧ b< -Real.log (ep*x 0) ∧ (x 1,x 2)∈a.target):
 ContDiffOn ℝ ∞ (fun x:V₃=>ep*h (-Real.log (ep*x 0),a.symm (x 1,x 2))) K:=by
 let J:=actualFixedRatioThreeOB
 let rad:V₃→ℝ:=fun x=>(J x).1
 let ang:V₃→Ω:=fun x=>(J x).2
 have rs:ContDiff ℝ ∞ rad:=contDiff_fst.comp J.contDiff
 have aas:ContDiff ℝ ∞ ang:=contDiff_snd.comp J.contDiff
 intro x hx
 have ok:=inBox x hx
 have prod₁:ContDiffAt ℝ ∞ (fun q=>ep*rad q) x:=contDiffAt_const.mul rs.contDiffAt
 have neglog:ContDiffAt ℝ ∞ (fun q=> -Real.log (ep*rad q)) x:=(prod₁.log (mul_pos pos ok.1).ne').neg
 have aa:ContMDiffAt CutModel I₂ ∞ ang x:=contMDiffAt_iff_contDiffAt.mpr aas.contDiffAt
 have ga:ContMDiffAt CutModel I₂ ∞ (fun y=>a.symm (ang y)) x:=
   (ks.contMDiffAt (a.open_target.mem_nhds ok.2.2)).comp x aa
 have pair:ContMDiffAt CutModel (RModel.prod I₂) ∞ (fun q=>(-Real.log (ep*rad q),a.symm (ang q))) x:=
   (contMDiffAt_iff_contDiffAt.mpr neglog).prodMk ga
 have inner:ContMDiffAt CutModel RModel ∞ (fun q=>h (-Real.log (ep*rad q),a.symm (ang q))) x:=
   (hs.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (-Real.log (ep*rad x),a.symm (ang x))∈Ioi b ×ˢ (univ:Set C) from ⟨ok.2.1,mem_univ _⟩))).comp x pair
 exact (contDiffAt_const.mul (contMDiffAt_iff_contDiffAt.mp inner)).contDiffWithinAt


/-- A true fixed-alpha roof whose own rescalings have the measured rates stays
inside one physical compact and remains smooth there. This uses only the actual
open height chart of this roof, not an independently chosen section. -/
theorem c30rTod6_the_single_true_subcritical_fixed_alpha_roof_has_one_compact_event_buffer_for_every_late_scale_on_its_original_angle
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
 (j:C)(b:ℝ)(h:ℝ×C→ℝ)(hs:ContMDiffOn (RModel.prod I₂) RModel ∞ h (Ioi b×ˢ(univ:Set C)))
 (ks:ContMDiffOn I₂ I₂ ∞ (chartAt Ω j).symm (chartAt Ω j).target)
 (O:Opens E)(r:ℝ)(rp:0<r):
 let k:=chartAt Ω j
 let p:=c30rTod5ExtremeRatioOneSpatialFoot (k j)
 let w:=fun ε (x:V₃)=>ε*h (-Real.log (ε*x 0),k.symm (x 1,x 2))
 actualAxisRepack.symm (0,p)∈O→
 (∀γ∈Ioo (0:ℝ) 1,∀n:ℕ,∃c≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈closedBall p r,‖iteratedFDeriv ℝ n (w ε) x‖≤c*ε^γ)→
 ∃d>0,closedBall p d⊆closedBall p r ∧ ∃K:Set E,IsCompact K ∧ Convex ℝ K ∧ K⊆O ∧
 MapsTo (actualGraphTiltedRepackImmersion (fun _:V₃=>(0:ℝ))) (closedBall p d) K ∧
 ∃θ>0,∀ε∈Ioo (0:ℝ) θ,ContDiffOn ℝ ∞ (w ε) (ball p d) ∧
   MapsTo (actualGraphTiltedRepackImmersion (w ε)) (closedBall p d) K:=by
 intro k p w pO jets
 let rr:V₃→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Ix3=>ℝ) 0
 let va:V₃→Ω:=fun x=>(x 1,x 2)
 have ac:Continuous va:=(show V₃→L[ℝ]ℝ from PiLp.proj 2 (fun _:Ix3=>ℝ) 1).continuous.prodMk
       (show V₃→L[ℝ]ℝ from PiLp.proj 2 (fun _:Ix3=>ℝ) 2).continuous
 let U:=ball p r ∩ ((rr ⁻¹' Ioo (0:ℝ) 4) ∩ va ⁻¹' k.target)
 have op:IsOpen U:=isOpen_ball.inter ((isOpen_Ioo.preimage rr.continuous).inter (k.open_target.preimage ac))
 have pe:=c30rTod5_the_ratio_one_spatial_foot_reads_the_original_radial_and_angular_columns (k j)
 have pu:p∈U:=by
   refine ⟨mem_ball_self rp,?_,?_⟩
   · change p 0∈Ioo (0:ℝ) 4
     rw [show p 0=1 from pe.1];constructor <;> norm_num
   · change (p 1,p 2)∈k.target
     rw [show (p 1,p 2)=k j from pe.2]
     exact k.map_source (mem_chart_source Ω j)
 obtain ⟨K,Kc,Kv,KO,d,dp,H,Hp,du,fit,_⟩:=
   c30rTod5_one_true_fixed_alpha_spacetime_room_contains_a_convex_buffer_for_whole_small_event_roofs_and_their_real_spatial_comparison_cubes O O.isOpen U op p pu pO
 have dr:closedBall p d⊆closedBall p r:=fun x hx=>ball_subset_closedBall (du hx).1
 obtain ⟨c,cz,δ,δp,rate⟩:=jets (1/2) (by constructor <;> norm_num) 0
 have ct:Continuous (fun ε:ℝ=>c*ε^(1/2:ℝ)):=continuous_const.mul (Real.continuous_rpow_const (by norm_num))
 have zv:c*(0:ℝ)^(1/2:ℝ)=0:=by rw [Real.zero_rpow (by norm_num : (1/2:ℝ)≠0),mul_zero]
 have th:Tendsto (fun ε:ℝ=>c*ε^(1/2:ℝ)) (𝓝 0) (𝓝 0):=by simpa only [zv] using ct.continuousAt (x:=0) |>.tendsto
 obtain ⟨a,ap,near⟩:=Metric.mem_nhds_iff.mp (show {ε:ℝ|c*ε^(1/2:ℝ)<H}∈𝓝 0 from th (Iio_mem_nhds Hp))
 let θ:=min (min δ a) (Real.exp (-b)/4)
 refine ⟨d,dp,dr,K,Kc,Kv,KO,(fun x hx=>fit (fun _:V₃=>(0:ℝ)) x hx (by simpa only [abs_zero] using Hp.le)),θ,lt_min (lt_min δp ap) (by positivity),?_⟩
 intro ε he
 have ed:ε<δ:=he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
 have ea:ε∈ball (0:ℝ) a:=by simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_pos he.1] using he.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
 refine ⟨sameActualFixedRoofSmoothOB k h b ks hs (ball p d) ε he.1 ?_,?_⟩
 · intro x hx
   have xu:=du (ball_subset_closedBall hx)
   have xb:x 0∈Ioo (0:ℝ) 4:=xu.2.1
   have deep:ε*x 0<Real.exp (-b):=by
     calc ε*x 0<ε*4:=mul_lt_mul_of_pos_left xb.2 he.1
          _<Real.exp (-b):=(lt_div_iff₀ (by norm_num : (0:ℝ)<4)).mp (he.2.trans_le (min_le_right _ _))
   have logd:= (Real.log_lt_iff_lt_exp (mul_pos he.1 xb.1)).mpr deep
   exact ⟨xb.1,by linarith only [logd],xu.2.2⟩
 · intro x hx
   apply fit _ _ hx
   have bound:=rate ε ⟨he.1,ed⟩ x (dr hx)
   rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at bound
   exact bound.trans (le_of_lt (near ea))

set_option maxRecDepth 8192 in
/-- On the already chosen physical Jacobi section, its *measured* lapse
itself (not an auxiliary sharp normal or a model) decays with every
spatial derivative and every exponent strictly below one. -/
theorem c30rTod6_the_actual_positive_Jacobi_lapse_of_the_original_old_section_decays_at_every_spatial_order_in_its_same_charged_fixed_alpha_end
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (aQ:adm.electric=Qe.a)(bQ:adm.magnetic=Qe.b)(ψQ:adm.twist=Qe.ψ)
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)[CompactSpace ↥i.val][PreconnectedSpace ↥i.val][Nonempty ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R i)(ch:ChartedSpace Ω ↥i.val)(man:letI:=ch;IsManifold I₂ ∞ ↥i.val)
    (e:OpenPartialHomeomorph Q (ℝ×↥i.val))(J₀:ℝ→↥i.val→M)(tr:↥i.val→ℝ×ℝ×ℝ)(l:ℝ)
    (cycles:∀z:NativeChain ↥i.val 1,nativeDel1 ↥i.val z=0→∃v:NativeChain ↥i.val 2,nativeDel2 ↥i.val v=z)
    (trace:∀y,Tendsto (fun v:ℝ=>let p:=J₀ v y;(adm.electric p,adm.magnetic p,adm.twist p)) atTop (𝓝 (tr y)))
    (gap:∀x∈H.outside,c30rOriginalF H x<1)(unit:N.a=1)
    {u:Q→ℝ}{harm:OpenPartialHomeomorph Q V₃}
    (Kold:RestMassActualOneGraphNativeADMBook H τ N u harm)(tag:Kold.hasNativeWindows)(kp:∀q,0<Kold.N q):
    letI:ChartedSpace Ω ↥i.val:=ch
    letI:IsManifold I₂ ∞ ↥i.val:=man
    letI:ChartedSpace V₃ Q:=H.actualOrbitChartedSpace
    letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
    ∀B:C30RTod5OneActualZeroGravityFixedAlphaMeasurementBase N Qe e D.P l,
    C30RTod6OneTrueMeasuredExtremeHeadComesFromItsOwnActualChargedGaussian N Qe R P i D e J₀ ch l B→
    ContMDiff CutModel RModel ∞ u→ContMDiff CutModel STModel ∞ (restMassActualOriginalGraphSection H τ N u)→
    ∀(b:ℝ)(h:ℝ×↥i.val→ℝ),ContMDiffOn (RModel.prod I₂) RModel ∞ h (Ioi b×ˢ(univ:Set ↥i.val))→
    ∀j:↥i.val,let k:=chartAt Ω j
      let p:=c30rTod5ExtremeRatioOneSpatialFoot (k j)
      let Ψ:=c30rTod5OriginalFixedAlphaCoordinateChange k B.Φ (-1)
      let X:=fun ε=>originalChargedScaledCorotatingEvent B.J j B.Γ B.Φ ε ∘ Ψ
      let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) H.g
      let w:=fun ε (x:V₃)=>ε*h (-Real.log (ε*x 0),k.symm (x 1,x 2))
      let jf:=fun ε=>actualGraphTiltedRepackImmersion (w ε)
      let q:=fun ε (x:V₃)=>e.symm (-Real.log (ε*x 0),D.P.eval (-(w ε x/ε)) (B.Φ (k.symm (x 1,x 2),-(x 0*w ε x))))
      ∀r>0,∀m>0,∀η>0,
      (∀ε∈Ioo (0:ℝ) η,∀x∈closedBall p r,
        X ε (jf ε x)=(N.product (u (q ε x),q ε x)).val ∧ q ε x∈e.source ∧
        ContMDiffAt NativeSpaceTimeModel STModel ∞ (X ε) (jf ε x) ∧
        m≤actualGraphNativeFullJetPressure (G ε) (actualGraphFullJetDisplay (w ε) x))→
      (∀γ∈Ioo (0:ℝ) 1,∀n:ℕ,∃c≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈closedBall p r,
        ‖iteratedFDeriv ℝ n (w ε) x‖≤c*ε^γ)→
      ∃d>0,∀γ∈Ioo (0:ℝ) 1,∀n:ℕ,∃c≥0,∃δ>0,∀ε∈Ioo (0:ℝ) δ,∀x∈closedBall p d,
        ‖iteratedFDeriv ℝ n (Kold.N ∘ q ε) x‖≤c*ε^γ:=by
  classical
  letI:ChartedSpace Ω ↥i.val:=ch
  letI:IsManifold I₂ ∞ ↥i.val:=man
  letI:ChartedSpace V₃ Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  intro B geom us ss b h hs j k p Ψ X G w jf q r rp m mp η ηp event jets
  obtain ⟨O,pO,ηa,ηap,inv,invp,ν,νp,clk,clkp,amb⟩:=
    c30rTod6_one_charged_physical_head_supplies_the_same_actual_stationary_column_and_all_ambient_jet_bounds_for_each_of_its_two_graphs
      adm N Qe aQ bQ ψQ R P i D ch man e J₀ tr l cycles trace gap B geom 1 ⟨zero_le_one,le_rfl⟩ j
  obtain ⟨d,dp,dr,K,Kc,Kv,KO,zfits,θ,θp,fit⟩:=
    c30rTod6_the_single_true_subcritical_fixed_alpha_roof_has_one_compact_event_buffer_for_every_late_scale_on_its_original_angle j b h hs (B.inverseAngle j) O r rp pO jets
  let T:=c30rTod6MeasuredOriginalKillingColumnOnThisFixedAlphaWriter B j
  let δ:=min ηa (min η θ)
  have δp:0<δ:=lt_min ηap (lt_min ηp θp)
  have na{ε:ℝ}(he:ε∈Ioo (0:ℝ) δ):ε∈Ioo (0:ℝ) ηa:=⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have nh{ε:ℝ}(he:ε∈Ioo (0:ℝ) δ):ε∈Ioo (0:ℝ) η:=⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have nf{ε:ℝ}(he:ε∈Ioo (0:ℝ) δ):ε∈Ioo (0:ℝ) θ:=⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have jet(n:ℕ):=(amb (ηa/2) ⟨half_pos ηap,half_lt_self ηap⟩).2.2.2.2.2.2 K Kc KO n 0
  have idG:=c30rSharpIdentityAtOriginalParameter Qe
  refine ⟨d/2,half_pos dp,?_⟩
  apply c30rTod6_each_measured_positive_lapse_on_a_genuine_charged_end_roof_has_all_true_spatial_jet_rates_on_the_same_physical_ball
    p d δ dp δp O K O.isOpen KO w G T (fun _ _=>(1:ℝ)) (fun ε=>Kold.N ∘ q ε) inv ν m invp.le νp mp
  · exact fun ε he=>(fit ε (nf he)).1
  · intro ε he i j
    simpa only [G,X,idG] using (amb ε (na he)).2.2.1 i j
  · exact fun ε he=>(amb ε (na he)).2.2.2.1
  · exact fun _ _=>contDiffOn_const
  · intro n i j
    obtain ⟨C,C0,cb⟩:=jet n
    exact ⟨C,C0,fun ε he y hy=>by simpa only [G,X,idG] using (cb ε (na he) y hy).1 i j⟩
  · intro n
    obtain ⟨C,C0,cb⟩:=jet n
    exact ⟨C,C0,fun ε he y hy=>(cb ε (na he) y hy).2.1⟩
  · intro n
    have cc:ContDiffOn ℝ ∞ (fun _:E=>(1:ℝ)) (univ:Set E):=contDiffOn_const
    obtain ⟨c,cp⟩:=Kc.bddAbove_image ((ContinuousOn.continuousOn_iteratedFDeriv cc isOpen_univ (by simp:(n:ℕ∞ω)≤∞)).norm.mono (subset_univ K))
    exact ⟨max 0 c,le_max_left _ _,fun ε he y hy=>(cp (mem_image_of_mem _ hy)).trans (le_max_right _ _)⟩
  · intro γ hγ n
    obtain ⟨c,c0,t,tp,rate⟩:=jets γ hγ n
    exact ⟨c,c0,t,tp,fun ε he x hx=>rate ε he x (dr (ball_subset_closedBall hx))⟩
  · exact fun ε he=>((fit ε (nf he)).2).mono_left ball_subset_closedBall
  · intro ε he x hx
    let z:=jf ε x
    have xr:=dr (ball_subset_closedBall hx)
    have live:=event ε (nh he) x xr
    have zo:=KO ((fit ε (nf he)).2 (ball_subset_closedBall hx))
    have original:(G ε z).det≤ -ν ∧ (G ε z).transpose=G ε z ∧ ‖(G ε z)⁻¹‖ ≤ inv ∧
        mfderiv NativeSpaceTimeModel STModel (X ε) z (T ε z)=H.T (X ε z) ∧ |T ε z 0|≤ε ∧ 0<c30rGlobalL Qe 1 (X ε z):=by
      obtain ⟨ge,sy,iv,push,leg,lp,_,_⟩:=(amb ε (na he)).2.2.2.2.2.1 z zo
      simpa only [z,G,X,T,idG] using And.intro ge (And.intro sy (And.intro iv (And.intro push (And.intro leg lp))))
    have sq:=c30rTod6_the_original_positive_Jacobi_lapse_in_its_own_moving_extreme_graph_has_the_exact_squared_native_pressure_read_of_the_true_Killing_column
      N unit Kold tag (X ε) (q ε) (w ε) (T ε) (ball p d) isOpen_ball x hx us ss
      (fit ε (nf he)).1 live.2.2.1 (fun y hy=>(event ε (nh he) y (dr (ball_subset_closedBall hy))).1)
      original.2.1 (isUnit_iff_ne_zero.mpr ((original.1.trans_lt (neg_lt_zero.mpr νp)).ne)) (mp.trans_le live.2.2.2) original.2.2.2.1
    exact ⟨original.2.2.1,original.1,live.2.2.2,original.2.2.2.2.1,kp _,by simpa only [G,Function.comp_apply,one_mul] using sq⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_single_true_subcritical_fixed_alpha_roof_has_one_compact_event_buffer_for_every_late_scale_on_its_original_angle
#print axioms EMClassification.Tod4.c30rTod6_the_actual_positive_Jacobi_lapse_of_the_original_old_section_decays_at_every_spatial_order_in_its_same_charged_fixed_alpha_end
