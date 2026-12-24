import C30RTod5TheActualPhysicalKillingScalarIsContinuousAndHasAUniformLowerBoundAcrossEitherTrueMixedEndR3
import C30RTod5SameFixedFourCanonicalTerminalsPayTheirUnchangedTrueInverseClockOnEveryLateNormalizedOrbit
import C30RSeatEndsEveryFixedGenuineEndOfTheSameOriginalMatchedClockOwnsTheSingleCapPhaseAndAngleChooserForItsFullRetainedAndInstalledPowerAndFirstJetAndPureCapTestsR4

namespace EMClassification.Tod4
open Set Filter Function Topology WedgeEdge C30RSeatEnds ClassificationInput
open Tod3.StationaryTransform Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.Recovery
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "Q" => C30RBase H

private theorem tod5_original_gaussian_reference_fibre_has_uniform_bounded_Killing_norm
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)[CompactSpace ↥i.val](D:PhysicalReferenceForOneOriginalMark R i)
    (up:Bool)(T κ:ℝ)(ch:ChartedSpace Ω ↥i.val)(u:↥i.val→ℝ)(V:ℝ×↥i.val→M)(N:(w:ℝ×↥i.val)→TVec (V w))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R P i up T ch D.P u V N κ):
    let J:=fun (r:ℝ)(v:ℝ×↥i.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V v,r • N v)
    ∃d>0,∃B≥0,∀r∈Ioo (0:ℝ) d,∀v:ℝ×↥i.val,-B≤c30rOriginalF H (J r v):=by
  classical
  intro J
  letI:ChartedSpace Ω ↥i.val:=ch
  letI:IsManifold PC ∞ ↥i.val:=model.2.1
  obtain ⟨_,_,_,regular,_,_,_,_,_,_,_,_,_,_,_,_,_,_,η,ep,fly⟩:=model
  let f:=fun q:ℝ×↥i.val=>c30rOriginalF H (J q.1 (0,q.2))
  have fc(y:↥i.val):ContinuousAt f (0,y):=by
    let e:=chartAt Ω y
    let x:ℝ×(ℝ×Ω):=(0,(0,e y))
    let A:=fun q:ℝ×(ℝ×Ω)=>J q.1 (q.2.1,e.symm q.2.2)
    obtain ⟨⟨q,O,op,xo,sub,same,raw⟩,_,_⟩:=regular 0 y
    have ac:ContinuousAt A x:=(raw x xo).2.1.continuousAt
    have ys:y∈e.source:=mem_chart_source Ω y
    let read:=fun q:ℝ×↥i.val=>(q.1,((0:ℝ),e q.2))
    have rc:ContinuousAt read (0,y):=
      continuousAt_fst.prodMk (continuousAt_const.prodMk ((e.continuousAt ys).comp continuous_snd.continuousAt))
    have ac₀:ContinuousAt A (read (0,y)):=ac
    have ac' : ContinuousAt (A∘read) (0,y):=ac₀.comp rc
    have aa : (A∘read)=ᶠ[𝓝 ((0:ℝ),y)](fun q:ℝ×↥i.val=>J q.1 (0,q.2)):=by
      filter_upwards [continuous_snd.continuousAt.eventually (e.open_source.mem_nhds ys)] with q qs
      change J q.1 (0,e.symm (e q.2))=_
      rw [e.left_inv qs]
    exact c30rTod5_the_unchanged_physical_Killing_norm_is_continuous_everywhere_in_the_original_spacetime.continuousAt.comp (ac'.congr aa)
  have B:=c30rTod5_local_true_stationary_norm_bounds_fit_one_uniform_positive_end_tail f (by
    intro y
    let B:=|f (0,y)|+1
    have hb:-B<f (0,y):=by dsimp only [B];linarith only [neg_abs_le (f (0,y))]
    refine ⟨B,add_nonneg (abs_nonneg _) zero_le_one,?_⟩
    exact ((fc y).eventually (Ioi_mem_nhds hb)).mono (fun q h _=>h.le))
  obtain ⟨d,dp,B,Bp,use⟩:=B
  refine ⟨min d η,lt_min dp ep,B,Bp,?_⟩
  intro r rr v
  let y:=D.P.eval (-v.1) v.2
  have yv:D.P.eval v.1 y=v.2:=by dsimp only [y];rw [←D.P.add,add_neg_cancel,D.P.zero]
  have g:=((fly r ⟨(neg_lt_zero.mpr ep).trans rr.1,rr.2.trans_le (min_le_right _ _)⟩ (0,y)).2.1 v.1)
  have flow:J r v=H.flow.eval (orientedStationaryTime up v.1) (J r (0,y)):=by
    change J r (0+v.1,D.P.eval v.1 y)=H.flow.eval (orientedStationaryTime up v.1) (J r (0,y)) at g
    simpa only [zero_add,yv,Prod.mk.eta] using g
  rw [flow,c30rTod5_the_unchanged_physical_Killing_norm_does_not_change_on_any_of_its_original_stationary_fibres]
  exact use r ⟨rr.1,rr.2.trans_le (min_le_left _ _)⟩ y

private theorem tod5_one_bounded_original_physical_radius_enters_every_positive_subtail
    {Y:Type*}(r:ℝ→Y→ℝ)(A:ℝ)(ap:0<A)
    (rate:∀s≥(0:ℝ),∀y,0<r s y ∧ r s y≤A*Real.exp (-s)):
    ∀δ>0,∃l,∀s≥l,∀y,r s y∈Ioo (0:ℝ) δ:=by
  intro δ dp
  let l:=max 0 (-Real.log (δ/A))+1
  refine ⟨l,?_⟩
  intro s hs y
  have hh:0≤s:=(le_max_left (0:ℝ) (-Real.log (δ/A))).trans
    ((lt_add_one _).le.trans hs)
  have sm:Real.exp (-s)<δ/A:=by
    have a: -Real.log (δ/A)≤max 0 (-Real.log (δ/A)):=le_max_right _ _
    have l':max 0 (-Real.log (δ/A))+1≤s:=hs
    exact (Real.exp_lt_exp.mpr (show -s<Real.log (δ/A) by linarith only [a,l'])).trans_eq (Real.exp_log (div_pos dp ap))
  exact ⟨(rate s hh y).1,(rate s hh y).2.trans_lt (by
    have h: A*Real.exp (-s)<A*(δ/A):=mul_lt_mul_of_pos_left sm ap
    exact h.trans_eq (by field_simp))⟩

/-- Only the unchanged actual physical end readers are used for the
Killing lower bound. Combining with the separate inverse price gives,
on one later normalized angular body, the two inner annular inputs of
the exact same installed deformation. -/
theorem c30rTod5_each_same_original_four_kind_end_book_pays_its_unmodified_Killing_lower_bound_and_inverse_pole_with_one_late_depth
    (adm N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (R:OriginalC30RSignedDegreeSection H)(P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (i:edgeComponents R.sectionSet)[CompactSpace ↥i.val](D:PhysicalReferenceForOneOriginalMark R i)
    {I:Type*}(old:ActualGraphNativeLogClockCollars Q I)(idx:I)
    (e:OpenPartialHomeomorph Q (ℝ×↥i.val))
    (U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old idx)
    (write:ℝ→↥i.val→M)(a:ℝ)(ha:U.cut≤a)
    (T:M→ℝ)(Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (read:∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p))
    (event:∀s>a,∀y,(N.product (0,U.chart.symm (s,y))).val=write s y)
    (germ:∀s>a,∀y,T=ᶠ[𝓝 (N.product (0,U.chart.symm (s,y))).val] U.time.t)
    (strong:OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport adm Qe R P i D e U.charted U.time.t write)
    (pc:Continuous (fun z:ℝ×↥i.val=>D.P.eval z.1 z.2)):
    ∃B≥0,∀u:ℝ,∃l:ℝ,∀s≥l,∀y:↥i.val,
      let q:=U.chart.symm (s,y);
      -B≤c30rOriginalF H (N.product (0,q)).val ∧ c30rTod5OriginalTrueOrbitInverseClock N q≤ -u:=by
  classical
  have inverse:=(c30rTod5_one_fixed_canonical_terminal_and_its_late_original_zero_reads_pay_the_entire_actual_inverse_clock_price
    adm N Qe R P i D old idx e U write a ha T Ts read event germ strong).2
  have lower:∃B≥0,∃l:ℝ,∀s≥l,∀y,-B≤c30rOriginalF H (write s y):=by
    rcases strong with plain|mixed
    · obtain ⟨up,sg,T₀,tp,per,ch,_,κ,u,V,n,model,base,which⟩:=plain
      let J:=fun (r:ℝ)(v:ℝ×↥i.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V v,r • n v)
      obtain ⟨d,dp,B,Bp,small⟩:=tod5_original_gaussian_reference_fibre_has_uniform_bounded_Killing_norm R P i D up T₀ κ ch u V n model
      refine ⟨B,Bp,?_⟩
      rcases which with ⟨rfl,ext⟩|⟨kp,ps,metric⟩
      · letI:ChartedSpace Ω ↥i.val:=ch
        letI:IsManifold PC ∞ ↥i.val:=model.2.1
        obtain ⟨A',owns,g,sg,pg,eg,A,ng,bal,gs,gp,pde,tuned,station,rad,W,Φ,readW,sm,init,ic,grp,inv,iso,per,static,motions,fly,lim,rates,clock,wr,_⟩:=ext
        let Γ:=fun y=>(-A)⁻¹*g y
        obtain ⟨Γ₀,bound⟩:=(isCompact_univ.image gs.continuous).bddAbove
        let A₀:=max 1 Γ₀
        have ap:0<A₀:=zero_lt_one.trans_le (le_max_left _ _)
        have rg(s:ℝ)(_ :0≤s)(y:↥i.val):0<Γ y*Real.exp (-s) ∧ Γ y*Real.exp (-s)≤A₀*Real.exp (-s):=
          ⟨mul_pos (gp _) (Real.exp_pos _),
           mul_le_mul_of_nonneg_right ((bound ⟨y,mem_univ _,rfl⟩).trans (le_max_right _ _)) (Real.exp_pos _).le⟩
        obtain ⟨l,ls⟩:=tod5_one_bounded_original_physical_radius_enters_every_positive_subtail (fun s y=>Γ y*Real.exp (-s)) A₀ ap rg d dp
        refine ⟨l,fun s sl y=>?_⟩
        rw [wr]
        exact small _ (ls s sl y) _
      · let A₀:=κ/2
        have ap:0<A₀:=half_pos kp
        have rg(s:ℝ)(sp:0≤s)(_:↥i.val):0<A₀*(Real.exp (-s))^2 ∧ A₀*(Real.exp (-s))^2≤A₀*Real.exp (-s):=by
          have rp:=Real.exp_pos (-s)
          have r₁:Real.exp (-s)≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr sp)
          have p:(Real.exp (-s))^2≤Real.exp (-s):=by nlinarith only [mul_nonneg rp.le (sub_nonneg.mpr r₁)]
          exact ⟨mul_pos ap (sq_pos_of_pos rp),mul_le_mul_of_nonneg_left p ap.le⟩
        obtain ⟨l,ls⟩:=tod5_one_bounded_original_physical_radius_enters_every_positive_subtail (fun s (_:↥i.val)=>A₀*(Real.exp (-s))^2) A₀ ap rg d dp
        refine ⟨l,fun s sl y=>?_⟩
        rw [ps.2.2.2.2 s y]
        exact small _ (ls s sl y) _
    · obtain ⟨_,k,O,b,A,_,_,_,_,mixed⟩:=mixed
      have consume {K:Type uM}[TopologicalSpace K](mark:↥i.val≃ₜK)
          (phys:OriginalMixedTerminalKeepsItsFullCanonicalSharpBookAndTheLiteralMarkedStationaryFlowOfAllRealTimesOnItsActualPositiveSquare H adm Qe D.P mark U.time.t write):
          ∃B≥0,∃l:ℝ,∀s≥l,∀y,-B≤c30rOriginalF H (write s y):=by
        obtain ⟨cm,im,sm,κ,T₀,a₀,η,Y,X,ρ,kp,tp,ap,ae,ep,per,atlas,_,_,_,cut,_,_,_,move⟩:=phys
        let L:=mark
        letI:CompactSpace K:=by
          constructor
          have hc:=isCompact_univ.image mark.continuous
          rwa [Set.image_univ,mark.surjective.range_eq] at hc
        let F:=fun z:ℝ×K=>L (D.P.eval z.1 (L.symm z.2))
        have fc:Continuous F:=L.continuous.comp (pc.comp (continuous_fst.prodMk (L.symm.continuous.comp continuous_snd)))
        have id₀(y:K):F (0,y)=y:=by simp only [F,D.P.zero,L.apply_symm_apply]
        have act(p:Ω)(pr:p∈truePositiveNormalSquare η)(s:ℝ)
            (sr:(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η)(y:K):
            Y ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,y))=H.flow.eval s (Y (p,y)):=by
          have w:=move p pr s sr (L.symm y)
          change H.flow.eval s (Y (p,L (L.symm y)))=Y (_,F (s,y)) at w
          simpa only [L.apply_symm_apply, clockedOriginalNormalMove] using w.symm
        obtain ⟨d,dp,B,Bp,lower⟩:=
          c30rTod5_both_mixed_physical_rindler_writers_give_one_lower_bound_of_their_unchanged_original_Killing_norm_on_the_whole_true_deep_body
            Y κ η ep F fc id₀ act atlas
        obtain ⟨l,ls⟩:=tod5_one_bounded_original_physical_radius_enters_every_positive_subtail (fun s (_:↥i.val)=>Real.exp (-s)) 1 zero_lt_one
          (fun s _ _=>⟨Real.exp_pos _,by rw [one_mul]⟩) d dp
        refine ⟨B,Bp,l,fun s sl y=>?_⟩
        rw [cut]
        exact lower _ (ls s sl y) (mark y)
      rcases mixed with ⟨all,emb,src,actual⟩|⟨hit,miss,actual⟩
      · exact consume emb.isEmbedding.toHomeomorph actual
      · exact consume (Homeomorph.refl _) actual
  obtain ⟨B,Bp,l,low⟩:=lower
  refine ⟨B,Bp,?_⟩
  intro u
  obtain ⟨d,h⟩:=inverse u
  refine ⟨max (a+1) (max l d),?_⟩
  intro s sl y q
  have sa:a<s:=(lt_add_one a).trans_le ((le_max_left _ _).trans sl)
  refine ⟨?_,(h s ((le_max_right l d).trans ((le_max_right _ _).trans sl)) y).2.2⟩
  change -B≤c30rOriginalF H (N.product (0,U.chart.symm (s,y))).val
  rw [event s sa y]
  exact low s ((le_max_left l d).trans ((le_max_right _ _).trans sl)) y

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_same_original_four_kind_end_book_pays_its_unmodified_Killing_lower_bound_and_inverse_pole_with_one_late_depth
