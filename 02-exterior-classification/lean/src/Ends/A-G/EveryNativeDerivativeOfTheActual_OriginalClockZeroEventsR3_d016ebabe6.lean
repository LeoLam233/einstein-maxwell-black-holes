import C30RSeatEndsTheOriginalExtremeBlackHoleEndHasItsLiteralRankOneDeformedMetricModelAndUniformErrorsInEveryNativeCorotatingJetOnAllTimesAndTheWholePhysicalErnstParameterIntervalR5
import C30RSeatEndsTheWholeParameterAnnularEstimatesOfTheSameGenuineDegenerateFieldDetermineExactlyTheAlreadyInstalledThreePotentialTraceOfItsActualPhysicalZeroTimeReaderR3
import C30RSeatEndsOnTheActualPositiveExtremeAnnulusTheWholeOriginalErnstFieldBookAndItsNativeLimitBothHaveGenuineSmoothJetsForEveryParameterAndAllTrueTimesR3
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
theorem the_original_full_field_word_remainders_on_the_genuine_extreme_end_use_the_actual_ADM_potential_trace_of_this_same_cut_clocks_positive_zero_events_on_every_real_angular_room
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
 ∃δ>0,∀a b:Ix4,∀I:List Ix4,∃L≥0,∀ε∈Ioo (0:ℝ) δ,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,
 |gncActualOrdinaryWord I (fun q=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s) q a b) z-
   gncActualOrdinaryWord I (fun q=>originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up i s q a b) z|≤L*ε ∧
   ContDiffAt ℝ ∞ (fun q=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s) q a b) z ∧
   ContDiffAt ℝ ∞ (fun q=>originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up i s q a b) z:=by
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
 let G:=fun ε=>restMassActualNativeSpacetimeTensorPull (X ε) H.g
 let G₀:=actualCorotatingLimitingMetric A Γ W Φ i
 let t:=originalSharpCorotatingWrittenVelocity D.P.eval up i
 let val:=fun m:M=>(adm.electric m,adm.magnetic m,adm.twist m)
 let pot:=fun (k:Fin 3)(ε:ℝ)(z:E)=>originalSharpADMPotentialSlot k (val (X ε z))
 let ref:=fun (k:Fin 3)(z:E)=>originalSharpADMPotentialSlot k (horizon ((chartAt Y i).symm (chargedGaussianAngleProjection z)))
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
 obtain ⟨η,ep,price⟩:=one_uniform_small_physical_dilation_preserves_all_word_prices_of_the_same_sharp_metric_on_the_whole_closed_original_parameter_interval Sₖ step (fun p=>p.1.property.1.le) (fun _=>O) (fun _=>oo) (fun _=>ho) f h fs ss ctrl param screen
 obtain ⟨ζ,ζp,reg⟩:=the_genuine_raw_physical_and_limiting_Ernst_books_have_smooth_metric_slots_at_every_true_positive_annular_point_on_one_uniform_range_of_dilations Sₖ step (fun p=>p.1.property.1.le) (fun _=>O) (fun _=>oo) (fun _=>ho) f h fs ss ctrl param screen
 refine ⟨min d (min η ζ),lt_min dp (lt_min ep ζp),?_⟩
 intro a b I
 obtain ⟨L,lp,est⟩:=price a b I
 refine ⟨L,lp,?_⟩
 intro ε hε s smem z hz
 let ee:↥(Ioo (0:ℝ) d):=⟨ε,hε.1,hε.2.trans_le (min_le_left _ _)⟩
 let p:Param:=(ee,⟨s,smem⟩)
 have phys:EqOn (fun w=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s) w a b)
   (fun w=>actualSharpEightValue (originalSharpSpacetimeBookEight a b (f p w))) O:=by
  intro w ow
  have k:=physical ε ee.property
  have act:=the_sharp_metric_of_the_unchanged_original_stationary_generator_is_exactly_the_finite_physical_reading_book_on_every_actual_receiving_frame Qe (X ε) w (t ε w) (k.2.2 w ow) s a b
  change _=actualSharpEightValue (originalSharpSpacetimeBookEight a b
    (originalSharpSpacetimeReadingBook s (G ε w) (t ε w) (adm.electric (X ε w)) (adm.magnetic (X ε w)) (adm.twist (X ε w))))
  rw [aeq,beq,teq]
  exact act.2
 have modelEq:EqOn (fun w=>actualSharpEightValue (originalSharpSpacetimeBookEight a b (h p w))) (fun w=>originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up i s w a b) U:=by
  intro w uw
  let h₀:=horizon (e.symm (β w))
  change actualSharpEightValue (originalSharpSpacetimeBookEight a b (originalSharpSpacetimeReadingBook s (G₀ w) (t 0 w) h₀.1 h₀.2.1 h₀.2.2))=_
  rw [vt w]
  exact the_original_Ernst_deformation_of_a_written_extreme_normal_form_is_its_same_true_rank_one_angular_screen_in_every_spacetime_slot G₀ w _ _ _ _ (gen w)
    (fun L lam=>by
      have geo:=the_same_true_degenerate_corotating_limiting_metric_has_the_actual_original_stationary_covector_and_its_rank_one_deformation_changes_only_the_same_angular_metric_and_the_common_scale A owns Γ gs gp pde radial W Φ read sm init ic grp inv iso static i w uw.1 uw.2 (gen w) L lam
      exact ⟨geo.1,geo.2.2⟩)
    s h₀.1 h₀.2.1 h₀.2.2 a b
 have realR:=reg p (hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))) z hz a b
 have fg:(fun w=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s) w a b)=ᶠ[𝓝 z](fun w=>actualSharpEightValue (originalSharpSpacetimeBookEight a b (f p w))):=by
   filter_upwards [oo.mem_nhds (ho hz)] with w qw using phys qw
 have mg:(fun w=>actualSharpEightValue (originalSharpSpacetimeBookEight a b (h p w)))=ᶠ[𝓝 z](fun w=>originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up i s w a b):=by
   filter_upwards [uo.mem_nhds (ku hz)] with w qw using modelEq qw
 refine ⟨?_,realR.1.congr_of_eventuallyEq fg,realR.2.congr_of_eventuallyEq mg.symm⟩
 rw [actualNH_native_word_agrees_on_the_same_open_room O oo I _ _ phys (ho hz),
   ←actualNH_native_word_agrees_on_the_same_open_room U uo I _ _ modelEq (ku hz)]
 exact est p (hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))) z hz

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_full_field_word_remainders_on_the_genuine_extreme_end_use_the_actual_ADM_potential_trace_of_this_same_cut_clocks_positive_zero_events_on_every_real_angular_room
