import C30RSeatEndsTheOriginalChargedExtremeEndOfTheMatchedExteriorPaysTheUniformFirstJetOfEveryActualInstalledCanonicalClosedSwitchOfItselfOnTheLiteralCofinalOuterAndInnerDoubleR5
import C30RSeatEndsTheActualInstalledExtremeClosedAnnuliOfTheSameCountedDoubleInheritPositivePhysicalGraphPressureAndBothTrueMeanCurvatureSignsFromTheirOwnChargedCanonicalJetR3
import C30RSeatEndsTheSameActualCanonicalChargedExtremeEndPaysItsOwnCompactPressureChamberAndBothUniformModelGraphCurvaturesOverAllTimesAndAllPhysicalParametersR3
import C30RSeatEndsTheActualThreePotentialTraceAndTheOriginalCountedChargedExtremeEndAloneProduceTheWholeUniformNonlinearADMSwitchJetBeforeAnyInteriorContinuationHasBeenProvedR2
import C30RSeatEndsTheSameOpenChargedEndPriceUniformBeforeAnyLateCutTransfersToEveryActuallyInstalledSignedClosedSwitchOfItsUnchangedMarkedInteriorAndHarmonicOuterRosterR6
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


open scoped Matrix.Norms.Elementwise
local notation "Mat" => (Matrix Ix4 Ix4 ℝ)
variable {GBase GTarget J₁ Lb:Type*}[TopologicalSpace GBase]{height:GBase→ℝ}{Ss:Set ℝ}
 {C₀:ActualPhysicalDoubleChartCover height GTarget SpaceModel}
local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
theorem the_same_original_canonical_extreme_horizon_pays_both_real_power_graph_curvature_signs_and_true_pressure_on_its_unmodified_collar_at_every_small_intrinsic_radius_independently_of_any_later_cut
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

 ∀(i:↥c.val)(K:Set (ℝ×Y)),IsCompact K→K⊆Icc (1/2:ℝ) 2 ×ˢMetric.ball (chartAt Y i i) (A i).d→
 ∀p∈Ioo (0:ℝ) 1,∀L>0,
 let π:E→L[ℝ]ℝ×Y:=(axisRead 1).prod chargedGaussianAngleProjection
 let X:=originalChargedScaledCorotatingEvent j i Γ Φ
 let written:=fun (ε s:ℝ)=>restMassActualNativeSpacetimeTensorPull (X ε) (c30rGlobalSharpTensor Qe s)
 let slope:=fun (a:ℝ)(w:E)(k:Ix3)=>if k=0 then c30rTod5DegenerateScaledPowerSlope L p a (w 1) else 0
 ∃η>0,∃cmin>0,∀ε∈Ioo (0:ℝ) η,∀s∈Icc (0:ℝ) 1,∀z∈π ⁻¹' K,
 let g:=written ε s
 let a:=ε^(1-p)
 (g z).det<0 ∧ 0<stationaryGraphPressure g (slope a) z ∧ 0<stationaryGraphPressure g (slope (-a)) z ∧
 chartVectorDivergence g (stationaryGraphNormalCoord g (slope a)) z≤ -cmin*a ∧
 cmin*a≤chartVectorDivergence g (stationaryGraphNormalCoord g (slope (-a))) z:=by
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

 intro i K compact band p pp L Lp π X written slope
 have foot:K⊆Ioi (0:ℝ)×ˢMetric.ball (chartAt Y i i) (A i).d:=fun x hx=>⟨lt_of_lt_of_le (by norm_num) (band hx).1.1,(band hx).2⟩
 have comm':∀s t x,Φ (D.P.eval (orientedStationaryTime up s) x,t)=D.P.eval (orientedStationaryTime up s) (Φ (x,t)):=fun s t x=>(comm _ _ _).symm
 obtain ⟨a₀,ap,cmb,cp,J,jc,jo,mdl⟩:=the_true_charged_extreme_launch_pays_one_compact_barrier_jet_body_and_both_physical_mean_curvature_margins_over_all_its_stationary_times_and_all_canonical_parameters
   A owns Γ gs gp pde D.P.eval up oriented zero W Φ sm init ic read comm' inv iso horizon hs potI i K compact band p L pp.1 pp.2 Lp
 obtain ⟨δr,drp,raw⟩:=words i K compact foot
 obtain ⟨B,bp,bound⟩:=the_same_physical_raw_and_cap_germs_on_an_actual_sharp_extreme_annulus_receive_a_uniform_genuine_first_jet_of_their_installed_tensors_directly_from_the_jointly_smooth_field_words Qe A Γ horizon D.P.eval up Φ i K δr drp raw
 obtain ⟨δ,dp,changeMean⟩:=the_actual_signed_inner_comparison_barriers_keep_their_true_pressure_and_mean_curvature_under_the_same_uniform_metric_jet_error_at_arbitrary_events_of_different_installed_late_cuts J jc jo (1-p) cmb B (by linarith only [pp.2]) (by linarith only [pp.1]) cp bp
 have powAt:ContinuousAt (fun e:ℝ=>e^(1-p)) 0:=Real.continuousAt_rpow_const _ _ (Or.inr (by linarith only [pp.2]))
 have small₀:(0:ℝ)^(1-p)<a₀:=by rwa [Real.zero_rpow (by linarith only [pp.2]:1-p≠0)]
 obtain ⟨r₀,rp,rsmall⟩:=Metric.eventually_nhds_iff.mp (powAt.eventually (gt_mem_nhds small₀))
 refine ⟨min (min δ δr) r₀,lt_min (lt_min dp drp) rp,cmb/2,half_pos cp,?_⟩
 intro ε he s ss z hz g amp
 have ed:ε∈Ioo (0:ℝ) δ:=⟨he.1,((lt_min_iff.mp (lt_min_iff.mp he.2).1).1)⟩
 have er:ε∈Ioo (0:ℝ) δr:=⟨he.1,((lt_min_iff.mp (lt_min_iff.mp he.2).1).2)⟩
 have h₀:dist ε 0<r₀:=by simpa only [Real.dist_eq,sub_zero,abs_of_pos he.1] using (lt_min_iff.mp he.2).2
 have small:amp∈Icc (0:ℝ) a₀:=⟨(Real.rpow_pos_of_pos he.1 _).le,(rsmall h₀).le⟩
 let lim:=originalSharpExtremePhysicalLimit A Γ horizon D.P.eval up i s
 obtain ⟨gs,ms,bz,df⟩:=bound ε er s ss z hz g lim (Filter.Eventually.of_forall fun _=>rfl) (Filter.Eventually.of_forall fun _=>rfl)
 have rate:‖actualPhysicalFullMetricJet g z-actualPhysicalFullMetricJet lim z‖≤B*ε:=
   max_le bz ((pi_norm_le_iff_of_nonneg (mul_nonneg bp he.1.le)).mpr df)
 have sy:(g z).transpose=g z:=by
    ext k l
    let w:=X ε z
    let v:=fun t:Ix4=>mfderiv STModel STModel (X ε) z (eAxis t)
    change c30rGlobalSharpTensor Qe s w (v l) (v k)=c30rGlobalSharpTensor Qe s w (v k) (v l)
    rw [c30rGlobalSharpEval,c30rGlobalSharpEval,actualMetric_symmetry H.g H.lorentz w (v l) (v k)]
    ring
 obtain ⟨mSym,mDiff,slopes,minus,plus⟩:=mdl s ss z hz amp small
 have pa:=slopes amp ⟨neg_le_self small.1,le_rfl⟩
 have ma:=slopes (-amp) ⟨le_rfl,neg_le_self small.1⟩
 have down:=changeMean ε ed g lim (slope amp) z (gs.differentiableAt (by simp)) mDiff pa.1 sy mSym pa.2 rate
 have ups:=changeMean ε ed g lim (slope (-amp)) z (gs.differentiableAt (by simp)) mDiff ma.1 sy mSym ma.2 rate
 exact ⟨down.1,down.2.1,ups.2.1,down.2.2.1 minus,ups.2.2.2 plus⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_original_canonical_extreme_horizon_pays_both_real_power_graph_curvature_signs_and_true_pressure_on_its_unmodified_collar_at_every_small_intrinsic_radius_independently_of_any_later_cut
