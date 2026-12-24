import C30RSeatEndsTheBareOriginalCanonicalSpacetimeHasOneGlobalClockAndCofinalPhysicalFillingWithTheSameThreePotentialsTheActualOrdinaryAtlasAndTheFullMarkedMixedStationaryFlow
import C30RSeatEndsTheCanonicalAngularBoundaryTracesOfTheThreeOriginalADMPotentialsAreSmoothInTheSelectedRimClockChartsOfTheSameWhollyAttainedOrPartlyMissingEnd
import C30RSeatEndsAnyOriginalCountedOrdinaryGaussianSpacetimeOwnsASingleSmoothAngularADMPotentialTripleThroughUnboundedPhysicalTimeAndEveryMovingLabelWithTheSameTrace
import C30RSeatEndsTheActualThreeADMPotentialsHaveOneStationarySheetTraceInvariantUnderBothTheTrueStationaryMotionAndItsPhysicalCorotatingChargedDriftOnTheVerySameZeroGravityEnd
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology TopologicalSpace ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open Tod3.Recovery Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V₃" => (ℝ×(ℝ×ℝ))
local notation "PC" => 𝓘(ℝ,Ω)
local notation "VC" => 𝓘(ℝ,V₃)
local notation "RRC" => (ModelWithCorners.prod RModel (ModelWithCorners.prod RModel PC))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
private theorem depthZero:Tendsto (fun s:ℝ=>Real.exp (-s)) atTop (𝓝 (0:ℝ)):=by
  apply Metric.tendsto_nhds.mpr
  intro δ hp
  filter_upwards [eventually_gt_atTop (-Real.log δ)] with x hx
  rw [Real.dist_eq,sub_zero,abs_of_pos (Real.exp_pos _)]
  exact (Real.exp_lt_exp.mpr (by linarith : -x<Real.log δ)).trans_eq (Real.exp_log hp)
private theorem movingGaugeLimit {C X:Type*}(trace:C→V₃)(Y:ℝ→ℝ→C→X)(A:X→V₃)
    (h:∀a>0,∃d>0,∀r∈Ioo (0:ℝ) d,∀t y,dist (A (Y r t y)) (trace y)<a)
    (r t:ℝ→ℝ)(v:ℝ→C)(y:C)(pos:∀x,0<r x)(van:Tendsto r atTop (𝓝 0))(inv:∀x,trace (v x)=trace y):
    Tendsto (fun s=>A (Y (r s) (t s) (v s))) atTop (𝓝 (trace y)):=by
  apply Metric.tendsto_nhds.mpr
  intro a ap
  obtain ⟨d,dp,room⟩:=h a ap
  filter_upwards [van (gt_mem_nhds dp)] with s hs
  simpa only [inv] using room (r s) ⟨pos s,hs⟩ (t s) (v s)

private theorem mixed {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm N:RestActualOriginalPhysicalEndReceipt H τ)
    {C K I:Type*}[TopologicalSpace C][TopologicalSpace K]{book:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I}{i:I}
    (W:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=C) book i)(J₀:ℝ→C→M)
    (l:ℝ)(hl:W.cut≤l)(event:∀s>l,∀y,(N.product (0,W.chart.symm (s,y))).val=J₀ s y)
    (P:StationaryFlow C)(Q:ActualNormalizedErnstPotentials H)(mark:C≃ₜK)
    (pack:OriginalMixedTerminalKeepsItsFullCanonicalSharpBookAndTheLiteralMarkedStationaryFlowOfAllRealTimesOnItsActualPositiveSquare H adm Q P mark W.time.t J₀):
    letI:=W.charted
    ∃tr:C→V₃,ContMDiff PC VC ∞ tr ∧ ∀y,Tendsto (fun s:ℝ=>let p:=J₀ s y;(adm.electric p,adm.magnetic p,adm.twist p)) atTop (𝓝 (tr y)):=by
  obtain ⟨_,_,_,κ,T,a,η,G,X,ρ,_,_,_,_,_,_,_,pot,_,_,zero,_⟩:=pack
  obtain ⟨A,B,_⟩:=pot
  obtain ⟨tr,hT,lim,_⟩:=the_full_or_partly_missing_original_canonical_ADM_traces_are_smooth_on_the_identical_physical_terminal_clock_and_read_the_same_actual_diagonal_limit adm N W l hl mark G κ A B (fun s hs y=>(event s hs y).trans (zero s y))
  refine ⟨tr,hT,?_⟩
  intro y
  have d:Tendsto (fun s:ℝ=>Real.exp (-s)) atTop (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.mpr
      ⟨depthZero,Eventually.of_forall (fun _=>Real.exp_pos _)⟩
  apply ((lim y).comp d).congr'
  filter_upwards with s
  change (adm.electric (G ((Real.exp (-s),Real.exp (-s)),mark y)),adm.magnetic (G ((Real.exp (-s),Real.exp (-s)),mark y)),adm.twist (G ((Real.exp (-s),Real.exp (-s)),mark y)))=
    (adm.electric (J₀ s y),adm.magnetic (J₀ s y),adm.twist (J₀ s y))
  rw [zero s y]

/-- The three coefficients used to deform the actual cap are limits of
the very same three original physical potentials on its specified genuine
time-zero events.  In the extreme case the point may rotate indefinitely;
in the two mixed cases the common zero itself need not be in spacetime. -/
theorem each_of_the_four_actual_clock_zero_readers_of_one_canonical_roster_carries_its_own_smooth_original_potential_triple_without_an_external_horizon_value
    {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}(adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
    (R:OriginalC30RSignedDegreeSection H)(F:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(c:edgeComponents R.sectionSet)
    [CompactSpace ↥c.val](D:PhysicalReferenceForOneOriginalMark R c)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×↥c.val))
    {I:Type*}{book:ActualGraphNativeLogClockCollars (OrbitSpace H.flow H.outside) I}{i:I}
    (W:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥c.val) book i)(J₀:ℝ→↥c.val→M)
    (l:ℝ)(hl:W.cut≤l)(event:∀s>l,∀y,(N₀.product (0,W.chart.symm (s,y))).val=J₀ s y)
    (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z)
    (pack:OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport adm Q R F c D e W.charted W.time.t J₀):
    letI:=W.charted
    ∃tr:↥c.val→V₃,ContMDiff PC VC ∞ tr ∧ ∀y,Tendsto (fun s:ℝ=>let p:=J₀ s y;(adm.electric p,adm.magnetic p,adm.twist p)) atTop (𝓝 (tr y)):=by
  classical
  rcases pack with ⟨up,us,T,Tp,Tf,ch,pch,κ,u,V,N,model,base,which⟩|⟨no,k,U,b,B,uo,du,dyn,owned,which⟩
  · subst ch
    letI:ChartedSpace Ω ↥c.val:=W.charted
    letI:IsManifold PC ∞ ↥c.val:=model.2.1
    let J:=fun (r:ℝ)(q:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V q,r • N q)
    rcases which with ⟨zeroK,ext⟩|⟨kp,nondeg,_⟩
    · subst κ
      obtain ⟨A,owns,g,sg,pg,eg,A₀,neg,bal,gs,gp,pde,tuned,station,rad,Wv,Φ,wr,sm,init,ic,grp,inv,iso,per,static,motions,flow,lim,rates,clock,zero,_⟩:=ext
      let Γ:=fun y=>(-A₀)⁻¹*g y
      obtain ⟨p,pp,δ,dp,f,fs,read,period,_,gen,_,rot⟩:=
        the_actual_counted_zero_gravity_reference_has_one_smooth_original_ADM_potential_triple_whose_true_screen_trace_is_invariant_under_both_of_its_genuine_angular_motions
        adm R c D up T W.charted u V N model ⟨T,Tp,Tf⟩ cycles A owns Γ gs gp pde station Wv Φ wr sm init ic grp
      let tr:=fun y:↥c.val=>f (0,0,y)
      have ins:ContMDiff PC RRC ∞ (fun y:↥c.val=>((0:ℝ),((0:ℝ),y))):=contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)
      refine ⟨tr,fs.comp ins,?_⟩
      let V₀:=fun p:M=>(adm.electric p,adm.magnetic p,adm.twist p)
      have all:∀a>0,∃d>0,∀r∈Ioo (0:ℝ) d,∀v y,dist (V₀ (J r (v,y))) (tr y)<a:=by
        intro a ha
        obtain ⟨d,hd,h⟩:=the_actual_continuous_periodic_signed_material_potentials_approach_their_own_original_trace_uniformly_over_all_affine_times_and_the_entire_compact_angle f fs.continuous p pp period gen a ha
        refine ⟨min d δ,lt_min hd dp,?_⟩
        intro r hr v y
        have h':=h r (by rw [abs_of_pos hr.1];exact hr.2.trans_le (min_le_left _ _)) v y
        rw [read r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩ v y] at h'
        exact h'
      intro y
      have small:Tendsto (fun s:ℝ=>Γ y*Real.exp (-s)) atTop (𝓝 (0:ℝ)):=by simpa only [mul_zero] using (tendsto_const_nhds (x:=Γ y)).mul depthZero
      simpa only [zero] using
        (movingGaugeLimit tr (fun r v y=>J r (v,y)) V₀ all (fun s:ℝ=>Γ y*Real.exp (-s)) (fun s=> -Real.exp s) (fun s=>Φ (y,s)) y (fun s=>mul_pos (gp y) (Real.exp_pos _)) small (fun s=>rot s y))
    · obtain ⟨_,_,_,_,zero⟩:=nondeg
      obtain ⟨tr,fs,_,all⟩:=the_original_pure_gaussian_rim_of_either_nonnegative_gravity_has_one_smooth_angular_potential_triple_with_a_genuine_uniform_original_event_limit_without_any_affine_time_bound adm R F c D up T κ W.charted u V N model ⟨T,Tp,Tf⟩
      refine ⟨tr,fs,?_⟩
      intro y
      have small:Tendsto (fun s:ℝ=>(κ/2)*(Real.exp (-s))^2) atTop (𝓝 (0:ℝ)):=by simpa only [zero_pow (by decide : 2≠0),mul_zero] using (tendsto_const_nhds (x:=κ/2)).mul (depthZero.pow 2)
      simpa only [zero] using
        (movingGaugeLimit tr (fun r v y=>J r (v,y)) (fun p:M=>(adm.electric p,adm.magnetic p,adm.twist p)) all (fun s:ℝ=>(κ/2)*(Real.exp (-s))^2)
          (fun s=> -((2*s-Real.log (κ/2))/(2*κ))) (fun _=>y) y (fun s=>mul_pos (by positivity) (sq_pos_of_pos (Real.exp_pos _))) small (fun _=>rfl))
  · rcases which with ⟨hU,hEmb,reg,whole⟩|⟨_,_,part⟩
    · exact mixed adm N₀ W J₀ l hl event D.P Q hEmb.isEmbedding.toHomeomorph whole
    · exact mixed adm N₀ W J₀ l hl event D.P Q (Homeomorph.refl ↥c.val) part

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_of_the_four_actual_clock_zero_readers_of_one_canonical_roster_carries_its_own_smooth_original_potential_triple_without_an_external_horizon_value
