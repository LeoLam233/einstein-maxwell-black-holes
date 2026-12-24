import C30RTod6OneOriginalChargedGaussianSuppliesTheSamePhysicalHorizonReadersAndAllMetricJetsOfItsOwnUncutExtremeMeasurementHead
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
open Tod3.Recovery EMClassification.Tod3.SpinObstruction.C30RSeatSpin


local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
local notation "EndBook" => (OriginalSharpSpacetimeReadingIndex→ℝ)
private def physicalErnstPower6 (ξ:ℝ)(b:Fin 8→ℝ):ℝ:=(actualSharpEightD b/actualSharpEightQ b)^ξ

private theorem smoothPhysicalErnstPower6 (ξ:ℝ):
 ContDiffOn ℝ ∞ (physicalErnstPower6 ξ) actualSharpEightOpen:=by
 have hLam{p:Fin 8→ℝ}(nz:1+p 0≠0):ContDiffAt ℝ ∞ actualSharpEightLambda p:=by
   unfold actualSharpEightLambda;fun_prop (disch:=assumption)
 have hq{p:Fin 8→ℝ}(nz:1+p 0≠0):ContDiffAt ℝ ∞ actualSharpEightQ p:=
   contDiffAt_const.sub ((hLam nz).mul (by fun_prop))
 have hd:ContDiff ℝ ∞ actualSharpEightD:=by unfold actualSharpEightD;fun_prop
 intro p hp
 have r:=hd.contDiffAt.div (hq hp.1.ne') hp.2.1.ne'
 exact ((show ContDiffAt ℝ ∞ (fun z=>(actualSharpEightD z/actualSharpEightQ z)^ξ) p from
   r.rpow_const_of_ne (div_pos hp.2.2 hp.2.1).ne')).contDiffWithinAt

private theorem genuineTotalErnstRatioRead6 {H:ClassificationInput (M:=M) (S:=S)}
 (Qe:ActualNormalizedErnstPotentials H)(X:E→M)(z v:E)(trueT:mfderiv STModel STModel X z v=H.T (X z))(s:ℝ):
 let g:=restMassActualNativeSpacetimeTensorPull X H.g
 let f:=originalSharpSpacetimeReadingBook s (g z) v (Qe.a (X z)) (Qe.b (X z)) (Qe.ψ (X z))
 let b:=originalSharpSpacetimeBookEight 0 0 f
 c30rGlobalL Qe s (X z)=actualSharpEightD b/actualSharpEightQ b:=by
 intro g f b
 have b1:b 1=c30rOriginalF H (X z):=
  (the_sharp_metric_of_the_unchanged_original_stationary_generator_is_exactly_the_finite_physical_reading_book_on_every_actual_receiving_frame Qe X z v trueT s 0 0).1
 have b0:b 0=s:=rfl
 have ba:b 2=Qe.a (X z):=rfl
 have bb:b 3=Qe.b (X z):=rfl
 have bp:b 4=Qe.ψ (X z):=rfl
 have sameD:actualPhysicalD H Qe.a Qe.b Qe.ψ s (X z)=actualSharpEightD b:=by
   unfold actualSharpEightD
   rw [b0,b1,ba,bb,bp]
   unfold actualPhysicalD actualPhysicalChi actualPhysicalErnst denominator Complex.normSq c30rOriginalF
   simp [Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring
 have sameQ:sharpQ (c30rSourceLambda s) (c30rOriginalF H (X z))=actualSharpEightQ b:=by
   unfold actualSharpEightQ actualSharpEightLambda
   rw [b0,b1]
   rfl
 exact congrArg₂ (·/·) sameD sameQ

/-- The positive physical range is chosen once, before the smooth reading or derivative. -/
private theorem allOriginalScalarReadingsOnTrueExtremeAnnulus6
 {P:Type*}(S:Set E)(step:P→ℝ)(en:∀p,0≤step p)(O:P→Set E)(oo:∀p,IsOpen (O p))(live:∀p,S⊆O p)
 (f h:P→E→EndBook)(fs:∀p,ContDiffOn ℝ ∞ (f p) (O p))(hs:∀p,ContDiffOn ℝ ∞ (h p) (O p))
 (ctrl:OriginalSharpAnnularJetControl S step f h)
 (parameter:∀p,∀z∈S,f p z none∈Icc (0:ℝ) 1 ∧ h p z none∈Icc (0:ℝ) 1)
 (screen:∀p,∀z∈S,originalSharpSpacetimeBookStationaryNorm (h p z)≤0):
 ∃δ>0,∀(F:(Fin 8→ℝ)→ℝ),ContDiffOn ℝ ∞ F actualSharpEightOpen→
 ∀I:List Ix4,∃L≥0,∀p,step p<δ→∀z∈S,
 |gncActualOrdinaryWord I (fun w=>F (originalSharpSpacetimeBookEight 0 0 (f p w))) z-
  gncActualOrdinaryWord I (fun w=>F (originalSharpSpacetimeBookEight 0 0 (h p w))) z|≤L*step p ∧
 ContDiffAt ℝ ∞ (fun w=>F (originalSharpSpacetimeBookEight 0 0 (f p w))) z ∧
 ContDiffAt ℝ ∞ (fun w=>F (originalSharpSpacetimeBookEight 0 0 (h p w))) z:=by
 classical
 obtain ⟨B,bp,_,_,bound⟩:=ctrl []
 let ball:=Metric.closedBall (0:EndBook) B
 have fb:∀p,MapsTo (f p) S ball:=fun p z hz=>by simpa only [ball,Metric.mem_closedBall,dist_zero_right,originalSharpAnnularVectorJet] using (bound p z hz).1
 have hb:∀p,MapsTo (h p) S ball:=fun p z hz=>by simpa only [ball,Metric.mem_closedBall,dist_zero_right,originalSharpAnnularVectorJet] using (bound p z hz).2.1
 have poly:ContDiff ℝ ∞ originalSharpSpacetimeBookStationaryNorm:=(the_original_physical_metric_row_and_norm_are_smooth_finite_functions_of_all_the_actual_stationary_and_metric_slots 0 0).1
 obtain ⟨C,cp,cb⟩:=all_actual_four_dimensional_words_of_a_smooth_nonlinear_parameterized_end_deformation_preserve_the_linear_physical_annulus_error S step en O oo live [] (univ:Set EndBook) ball isOpen_univ (isCompact_closedBall _ _) (convex_closedBall _ _) (subset_univ _) _ poly.contDiffOn f h fs hs (fun _ _ _=>mem_univ _) (fun _ _ _=>mem_univ _) fb hb ctrl
 let δ:ℝ:=1/(2*(C+1))
 have den:0<2*(C+1):=by linarith
 have δp:0<δ:=div_pos zero_lt_one den
 let P':= {p:P // step p<δ}
 let real:=fun p:P'=>step p.val
 let K:=ball∩{p:EndBook|p none∈Icc (0:ℝ) 1 ∧ originalSharpSpacetimeBookStationaryNorm p≤1/2}
 have kc:IsCompact K:=(isCompact_closedBall _ _).inter_right ((isClosed_Icc.preimage (continuous_apply none)).inter (isClosed_le poly.continuous continuous_const))
 have hold:∀p:P',MapsTo (h p.val) S K:=fun p z hz=>⟨hb _ hz,(parameter _ z hz).2,(screen _ z hz).trans (by norm_num)⟩
 have actual:∀p:P',MapsTo (f p.val) S K:=by
  intro p z hz
  refine ⟨fb _ hz,(parameter _ z hz).1,?_⟩
  have near:|originalSharpSpacetimeBookStationaryNorm (f p.val z)-originalSharpSpacetimeBookStationaryNorm (h p.val z)|≤C*step p.val:=cb p.val z hz
  have low:0≤step p.val:=en _
  have w:=((lt_div_iff₀ den).mp p.property)
  nlinarith only [le_abs_self (originalSharpSpacetimeBookStationaryNorm (f p.val z)-originalSharpSpacetimeBookStationaryNorm (h p.val z)),near,screen p.val z hz,low,w]
 have ctrl':OriginalSharpAnnularJetControl S real (fun p:P'=>f p.val) (fun p:P'=>h p.val):=by
  intro I;obtain ⟨b,b0,l,l0,atp⟩:=ctrl I;exact ⟨b,b0,l,l0,fun p=>atp p.val⟩
 refine ⟨δ,δp,?_⟩
 intro F Fs I
 let read:=originalSharpSpacetimeBookEight 0 0
 let U:=read ⁻¹' actualSharpEightOpen
 have rs:ContDiff ℝ ∞ read:=(the_original_physical_metric_row_and_norm_are_smooth_finite_functions_of_all_the_actual_stationary_and_metric_slots 0 0).2
 obtain ⟨op,_,good⟩:=actual_sharp_eight_physical_readings_are_smooth_on_their_true_positive_parameter_room
 have uo:IsOpen U:=op.preimage rs.continuous
 have ku:K⊆U:=fun _ hq=>good _ hq.2.1 hq.2.2
 have composed:ContDiffOn ℝ ∞ (F ∘ read) U:=Fs.comp rs.contDiffOn (fun _ e=>e)
 obtain ⟨l,lp,price⟩:=the_native_four_dimensional_end_jets_of_a_parameterized_deformation_only_need_its_compact_actual_value_range_inside_the_true_nonsingular_room
   S real (fun p=>en p.val) (fun p:P'=>O p.val) (fun p=>oo _) (fun p=>live _) U K uo kc ku
   (F ∘ read) composed _ _ (fun p=>fs p.val) (fun p=>hs p.val) actual hold ctrl' I
 refine ⟨l,lp,?_⟩
 intro p hp z hz
 have h₁:=composed.contDiffAt (uo.mem_nhds (ku (actual (⟨p,hp⟩:P') hz)))
 have h₂:=composed.contDiffAt (uo.mem_nhds (ku (hold (⟨p,hp⟩:P') hz)))
 exact ⟨price ⟨p,hp⟩ z hz,h₁.comp z ((fs p).contDiffAt ((oo p).mem_nhds (live p hz))),h₂.comp z ((hs p).contDiffAt ((oo p).mem_nhds (live p hz)))⟩

theorem c30rTod6_the_original_Ernst_denominator_and_every_real_power_on_the_same_charged_horizon_have_their_own_full_uniform_spacetime_jet_errors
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
 (∀s y,J₀ s y=j (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))→
 (∀y,Tendsto (fun s:ℝ=>let m:=J₀ s y;(adm.electric m,adm.magnetic m,adm.twist m)) atTop (𝓝 (horizon y)))→
 ContMDiff PC 𝓘(ℝ,V₃) ∞ horizon ∧ (∀s y,horizon (D.P.eval s y)=horizon y) ∧
 (∀s y,horizon (Φ (y,s))=horizon y) ∧
 ∀(i:↥c.val)(K:Set (ℝ×Y)),IsCompact K→K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Y i i) (A i).d→
 let π:E→L[ℝ]ℝ×Y:=(axisRead 1).prod chargedGaussianAngleProjection
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let G₀:=actualCorotatingLimitingMetric A Γ W Φ i
 let t:=originalSharpCorotatingWrittenVelocity D.P.eval up i
 let ref:=fun (a:Fin 3)(z:E)=>originalSharpADMPotentialSlot a (horizon ((chartAt Y i).symm (chargedGaussianAngleProjection z)))
 let L₀:=fun (s:ℝ)(z:E)=>(fun q:Fin 8→ℝ=>actualSharpEightD q/actualSharpEightQ q) (originalSharpSpacetimeBookEight 0 0 (actualSharpEndBookOfTrace s G₀ (t 0) ref z))
 ∃δ>0,∀ξ:ℝ,∀I:List Ix4,∃C≥0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,
 |gncActualOrdinaryWord I (fun q=>(c30rGlobalL Qe s (X ε q))^ξ) z-
  gncActualOrdinaryWord I (fun q=>(L₀ s q)^ξ) z|≤C*ε ∧
 ContDiffAt ℝ ∞ (fun q=>(c30rGlobalL Qe s (X ε q))^ξ) z ∧ ContDiffAt ℝ ∞ (fun q=>(L₀ s q)^ξ) z:=by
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
 intro Q j A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static J₀ installed zero installedTrace
 obtain ⟨horizon,hs,ht,hw,actual⟩:=the_same_genuine_extreme_physical_writer_and_its_three_original_ADM_primitive_fields_pay_uniform_joint_word_bounds_and_linear_errors_on_every_compact_spatial_annulus_at_all_times adm R c up period T tp D ch u V N model cycles A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso per station comm static
 have ident:horizon=installed:=by
   apply a_single_genuine_native_annulus_in_each_existing_launch_chart_forces_the_literal_extreme_ADM_trace_in_every_slot_of_its_full_field_book A Γ Φ inv (fun m=>(adm.electric m,adm.magnetic m,adm.twist m)) J₀ zero installed horizon installedTrace
   intro i K kc foot π X
   obtain ⟨d,dp,O,_,_,_,_,_,pprice⟩:=actual i K kc foot
   exact ⟨d,dp,O,pprice⟩
 subst installed
 refine ⟨hs,ht,hw,?_⟩
 intro i K kc foot π X
 intro G₀ t ref L₀
 let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) H.g
 let val:=fun m:M=>(adm.electric m,adm.magnetic m,adm.twist m)
 let pot:=fun (k:Fin 3)(ε:ℝ)(z:E)=>originalSharpADMPotentialSlot k (val (X ε z))
 obtain ⟨d,dp,O,oo,ho,physical,gprice,vprice,pprice⟩:=actual i K kc foot
 let Sₖ:=π ⁻¹' K
 let Param:=↥(Ioo (0:ℝ) d) × ↥(Icc (0:ℝ) 1)
 let step:=fun p:Param=>p.1.val
 let f:=fun p:Param=>actualSharpEndBookOfSlots p.1.val p.2.val G t pot
 let h:=fun p:Param=>actualSharpEndBookOfTrace p.2.val G₀ (t 0) ref
 obtain ⟨fs,ss,ctrl⟩:=each_exact_original_positive_dilation_and_closed_deformation_parameter_share_one_spatial_end_field_book_with_all_true_word_prices Sₖ O oo ho d G G₀ t (t 0) pot ref gprice vprice pprice
 let e:=chartAt Y i
 let β:=chargedGaussianAngleProjection
 let U:=π ⁻¹' ((Ioi (0:ℝ))×ˢMetric.ball (e i) (A i).d)
 have uo:IsOpen U:=(isOpen_Ioi.prod Metric.isOpen_ball).preimage π.continuous
 have ku:Sₖ⊆U:=fun _ hz=>foot hz
 let plane:=fun w:ℝ×Y=>e (D.P.eval (orientedStationaryTime up w.1) (e.symm w.2))
 let gen:=fun z:E=>fderiv ℝ plane (0,β z) (1,0)
 have vt(z:E):t 0 z=(gen z).1 • eAxis 2+(gen z).2 • eAxis 3:=by
   simp [t,originalSharpCorotatingWrittenVelocity,gen,plane,e,β]

 have screen(p:Param)(z:E)(hz:z∈Sₖ):originalSharpSpacetimeBookStationaryNorm (h p z)≤0:=by
   rw [show originalSharpSpacetimeBookStationaryNorm (h p z)= -(chartB G₀ z (t 0 z) (t 0 z)) from
       the_true_field_book_stationary_square_of_any_limiting_matrix_is_its_actual_bilinear_value_on_the_same_written_velocity p.2.val G₀ z (t 0 z) _ _ _ ,vt]
   exact (the_same_true_degenerate_corotating_limiting_metric_has_the_actual_original_stationary_covector_and_its_rank_one_deformation_changes_only_the_same_angular_metric_and_the_common_scale A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso static i z (ku hz).1 (ku hz).2 (gen z) 1 0).2.1
 have param(p:Param)(z:E)(_hz:z∈Sₖ):f p z none∈Icc (0:ℝ) 1 ∧ h p z none∈Icc (0:ℝ) 1:=⟨p.2.property,p.2.property⟩
 obtain ⟨η,ep,price⟩:=allOriginalScalarReadingsOnTrueExtremeAnnulus6 Sₖ step (fun p=>p.1.property.1.le)
   (fun _=>O) (fun _=>oo) (fun _=>ho) f h fs ss ctrl param screen
 refine ⟨min d η,lt_min dp ep,?_⟩
 intro ξ I
 obtain ⟨L,lp,est⟩:=price (physicalErnstPower6 ξ) (smoothPhysicalErnstPower6 ξ) I
 refine ⟨L,lp,?_⟩
 intro ε hε s smem z hz
 let ee:↥(Ioo (0:ℝ) d):=⟨ε,hε.1,hε.2.trans_le (min_le_left _ _)⟩
 let p:Param:=(ee,⟨s,smem⟩)
 have phys:EqOn (fun w=>(c30rGlobalL Qe s (X ε w))^ξ)
   (fun w=>physicalErnstPower6 ξ (originalSharpSpacetimeBookEight 0 0 (f p w))) O:=by
  intro w ow
  let r:=fun (a b:ℝ)=> (a/b)^ξ
  change _ = physicalErnstPower6 ξ (originalSharpSpacetimeBookEight 0 0
      (originalSharpSpacetimeReadingBook s (G ε w) (t ε w) (adm.electric (X ε w)) (adm.magnetic (X ε w)) (adm.twist (X ε w))))
  rw [aeq,beq,teq]
  exact congrArg (fun a:ℝ=>a^ξ) (genuineTotalErnstRatioRead6 Qe (X ε) w (t ε w) ((physical ε ee.property).2.2 w ow) s)
 have fg: (fun q=>(c30rGlobalL Qe s (X ε q))^ξ)=ᶠ[𝓝 z]
  (fun q=>physicalErnstPower6 ξ (originalSharpSpacetimeBookEight 0 0 (f p q))):=by
   filter_upwards [oo.mem_nhds (ho hz)] with q hq using phys hq
 obtain ⟨pr,fr,hr⟩:=est p (hε.2.trans_le (min_le_right _ _)) z hz
 refine ⟨?_,fr.congr_of_eventuallyEq fg,hr⟩
 rw [actualNH_native_word_agrees_on_the_same_open_room O oo I _ _ phys (ho hz)]
 exact pr
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_Ernst_denominator_and_every_real_power_on_the_same_charged_horizon_have_their_own_full_uniform_spacetime_jet_errors
