import C30RTod5TheActualOriginalParameterMakesTheWholeSamePhysicalDoubleTemporalBeforeAnyMaximalSurfaceR2
import C30RTod5TheFixedOldHarmonicRoomTestAndItsActualMeasuredEllipticFluxPayTheUniformHeightAcrossBothRealBufferedOuterPages
import C30RTod5TheTrueCartesianPhysicalHomeTransfersToAnExplicitlyRegisteredOldSolverAndItsIdenticalReferenceGram
import C30RTod5TheActualHarmonicOldMetricCarriesItsOneUniformFarThresholdAndAllTrueCartesianCutoffPricesForEveryLatePhysicalRadiusR3
import C30RTod5TheTwoActualHarmonicPagesProduceTheirOneCommonContinuousTestHeightAndItsFixedCompactTransitionBeforeChoosingAnyLateDoubleR4
import C30RTod5TheTrueCartesianEndpointWithZeroShiftIsAlsoStaticInEveryActualOldStationarySolverFrame

namespace EMClassification.Tod4
open Set Filter Function Topology Metric Matrix MeasureTheory
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BoundedContinuousFunction BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local notation "Ω"=>ℝ×ℝ

variable {M U I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U][ChartedSpace SpaceModel U][IsManifold STModel ∞ M][IsManifold CutModel ∞ U]
  [Fintype I] {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}
local notation "Q"=>C30RBase H
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]{J:I→Type*}

set_option maxHeartbeats 0 in
/-- The entire required outer harmonic annulus of the original even
old maximal graph has one uniform absolute height. The only height
input is on a fixed compact set of the original quotient, independent
of the physical outer cutoff. No uniform graph pressure is assumed. -/
theorem c30rTod5_the_original_actual_old_solution_is_uniformly_bounded_on_its_real_far_annuli_by_one_fixed_compact_original_height
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (t₂:T2Space Q)
    (k:OpenPartialHomeomorph Q SpaceModel)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(B:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B)(Bp:0<B)
    (reader:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q)
    (book:ActualGraphNativeLogClockCollars Q I)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)
    (l:I)(mark:Y l→ActualEndUnitSphere)(src:(e l).source=eAF.source)
    (angs:∀q,((e l) q).1=(eAF q).1 ∧ mark ((e l) q).2=(eAF q).2)
    (sep:Pairwise (Disjoint on (fun i=>(e i).source)))
    (room:(book.room l:Set Q)=(e l).source)(depth:book.depth l=fun q=>(e l q).1):
    ∃(r₀:ℝ)(Kstar:Set Q)(bound:ℝ→ℝ),1<r₀ ∧ IsCompact Kstar ∧
    ∀(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)(φ:I→ℝ→ℝ)
      (X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σi,J i) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L I)
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R ({(1:ℝ)}:Set ℝ))
      (P:C30RTod5OriginalAngularCapSeed R ({(1:ℝ)}:Set ℝ)),
      (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)→
      (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)→
      (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)→
      R.label=Sigma.fst→R.side l=Subtype.val ⁻¹' (e l).source→
      ∀(g:ℝ),0<g→(∀x,p l x=g*(Real.exp (c l)-Real.exp x))→
      (∀x,φ l x=g*(Real.exp (c l)-Real.exp x))→
      φ l (c l)=0→StrictAnti (φ l)→
      let ε:=c30rTod5OriginalRatioScale true (c l)
      r₀<2*ε→(2*g*ε<1)→R.lo l=g*ε→R.hi l=2*g*ε→
      P.kind l=.asymptoticallyFlat→P.timeUnits l=N.a→P.gapUnits l=g→P.scale l=ε→
      (∀j:J l,let n:=fun β:Ω=>(mark ((θ l j).symm β)).val
        ∀β∈(θ l j).target,DifferentiableAt ℝ n β ∧
        ∀r:ℝ,∀a d:ℝ×Ω,
          let E:=fderiv ℝ (fun w:ℝ×Ω=>w.1 • n w.2) (r,β)
          inner ℝ (E a) (E d)=a.1*d.1+r^2*P.γ ⟨l,j⟩ (1,β) a.2 d.2)→
      let K:=c30rTod5SameOriginalCut e c
      let d:K→ℝ:=X.radius∘Subtype.val
      let D:=ActualFillingDouble d
      let C:=A.closedWrittenDoubleCover.repackNative L
      letI:=C.sameChartedSpace d
      ∀[IsManifold CutModel ∞ D][CompactSpace D][PreconnectedSpace D][SecondCountableTopology D]
        [MeasurableSpace D][BorelSpace D],
      ∀(old:Bool×Q)(terminal:Σi,J i)(q₀:K)
        (j:D→C30RTod5SignedFillIndex H (Σi,J i))(Js:∀x,x∈(C.chart (j x)).source),
      letI:Nonempty D:=⟨actualFillingDoubleIncl d true q₀⟩
      let Z:=W.actualWholePhysicalFill old terminal
      ∀(A':ActualSpatialMetricAtlas D),
      (∀x,A'.chart x=C.chart (j x))→
      (∀w y,A'.metric w y=actualFillingAdaptedSpatialMetric (Z.actualTensor 1 (j w) y))→
      ∀[IsFiniteMeasure A'.volume],
      ∀(F:C30RTod5ActualSameFillingSharpFamily A')(u:D→ᵇℝ),
      C30RTod5ActualNormalizedSharpZero F (actualFillingDoubleIncl d true q₀) 1 u→
      (∀q:K,u (actualFillingDoubleIncl d false q)=u (actualFillingDoubleIncl d true q))→
      (∀x y,F.G 1 x y=Z.actualTensor 1 (j x) y)→
      (∀p,ContMDiffOn CutModel CutModel ∞ (A'.chart p).symm (A'.chart p).target)→
      ∀B₀>0,(∀x:D,x.val.2.val∈Kstar→|u x|≤B₀)→
      ∀q:K,q.val∈(e l).source→‖k q.val‖∈Ioo r₀ (2*ε)→
        ∀b:Bool,|u (actualFillingDoubleIncl d b q)|≤bound B₀:=by
  classical
  letI : T2Space Q := t₂
  letI:=H.actualOrbitChartedSpace
  obtain ⟨S₁,geom⟩:=c30rTod5_the_three_actual_outer_regions_of_the_same_signed_filling_read_one_cartesian_cutoff_tensor_at_every_real_buffer_point
    N Qe k eAF B AF Bp reader e θ l mark src angs
  obtain ⟨S₂,m₀,Mt,ma,α,J₀,S₂p,SB,m₀p,Mtp,map,αp,Jp,metric⟩:=
    c30rTod5_the_same_original_harmonic_cartesian_metric_pays_all_uniform_weak_comparison_slots_and_its_actual_two_nonlinear_cutoff_endpoints N k eAF B AF
  obtain ⟨R₀,RB,RP,RD,KT,SE,KS,KI,CUT⟩:=AF
  let a:=max (max S₁ S₂) (Real.exp (book.start l))+1
  let r₀:=a+1
  have rise:max (max S₁ S₂) (Real.exp (book.start l))<a:=lt_add_one _
  have aa:S₂<a:=((le_max_right _ _).trans (le_max_left _ _)).trans_lt rise
  have aa₁:S₁<a:=((le_max_left _ _).trans (le_max_left _ _)).trans_lt rise
  have ap:0<a:=(zero_lt_one.trans_le S₂p).trans aa
  have ar:a<r₀:=lt_add_one _
  have br:1<r₀:=(S₂p.trans_lt aa).trans ar
  have ht:book.start l≤Real.log ((a+r₀)/2):=by
    rw [←Real.log_exp (book.start l)]
    exact Real.log_le_log (Real.exp_pos _) (le_of_lt ((le_max_right _ _).trans_lt (rise.trans (by linarith only [ar]))))
  have sources:(e l).source⊆k.source:=by rw [src,SE];exact fun _ h=>h.1
  have log(q:Q)(Qq:q∈(e l).source):(e l q).1=Real.log ‖k q‖:=(angs q).1.trans (reader q (src ▸ Qq)).1
  have nr(q:Q)(Qq:q∈(e l).source):0<‖k q‖:=by
    have s:q∈eAF.source:=src ▸ Qq
    rw [SE] at s
    exact Bp.trans s.2
  have cf(y:SpaceModel)(hy:a<‖y‖):y∈k.target ∧ k.symm y∈(e l).source:=by
    have BQ:B<‖y‖:=SB.trans_lt (aa.trans hy)
    have yt:y∈k.target:=by rw [KT];exact RB.trans BQ
    exact ⟨yt,by rw [src,SE];exact ⟨k.map_target yt,by rw [k.right_inv yt];exact BQ⟩⟩
  obtain ⟨K1,Kc,tests⟩:=
    c30rTod5_the_actual_two_outer_pages_have_one_smooth_native_padded_test_and_one_continuous_cartesian_height_after_the_fixed_original_compact_transition
      book e l sep k room depth sources log a r₀ ap ar ht nr cf
  let bmax:=max 1 ((α+2*3)/(1/2))
  let dmax:=α+2*3*bmax
  let Emax:=(m₀/Real.sqrt dmax)*(1/2)
  let Lmax:=3*Mt/ma*J₀
  let bound:=fun B₀=>B₀+2*(8/(3*((volume : Measure SpaceModel).real (ball (0:SpaceModel) 1))))*
    (bmax*graphUnitAreaPrice+Real.sqrt graphUnitAreaPrice*(Lmax*Real.sqrt (128*Real.pi)/Emax))
  refine ⟨r₀,K1,bound,br,Kc,?_⟩
  intro c pρ φ X L A R W P dom read install tags side Gg Gp pEq φEq atc anti ε late small low high kind time gap scale polar
    K d D C ms cs pcs sc μ bor old terminal q₀ j Js Z A' chart measured fin F u sol even exactG he B₀ BP compactHeight q qs qr b
  letI:ChartedSpace SpaceModel D:=C.sameChartedSpace d
  letI:Nonempty D:=⟨actualFillingDoubleIncl d true q₀⟩
  have ep:0<ε:=by change 0<Real.exp (c l)/3;positivity
  have expE:9*ε/4≤Real.exp (c l):=by change 9*(Real.exp (c l)/3)/4≤Real.exp (c l);linarith only [Real.exp_pos (c l)]
  let a₀:=(a+r₀)/2
  let O:Set SpaceModel:={y|a₀<‖y‖ ∧ ‖y‖<17*ε/8}
  let Ann:Set SpaceModel:={y|r₀<‖y‖}∩ball (0:SpaceModel) (2*ε)
  obtain ⟨E,v,w,Es,Et,Er,Eincl,Ep,vs,wc,wr,loc,rim,disj,Sopen,Simage,Veq,off⟩:=
    tests c φ X atc anti q₀ ε ep late expE u sol.1 even B₀ BP compactHeight
  let S:=fun b=>(E b).source∩(E b) ⁻¹' Ann
  have htgt(b:Bool):(E b).target=O:=Et b
  have Oo:IsOpen O:=by rw [←htgt true];exact (E true).open_target
  have lateO(y:SpaceModel)(hy:y∈O):S₂<‖y‖:=aa.trans ((show a<a₀ by dsimp only [a₀];linarith).trans hy.1)
  let V:=fun z:SpaceTimeModel=>(restMassActualProductChartRead N.product k 1 z).val
  let Rraw:=fun y:SpaceModel=>restMassActualNativeSpacetimeTensorPull V H.g (restTimeWrittenSlice 0 y)
  let Flat:=c30rTod5ActualTimeSpatialBlock (-N.a^2) (1:Matrix Ix3 Ix3 ℝ)
  let Gcart:=fun y:SpaceModel=>c30rTod5GenuineNativeTemporalCutoff (Rraw y) Flat (Real.smoothTransition ((‖y‖-ε)/ε))
  let G:Cov2:=fun z=>Gcart (actualAxisRepack z).2
  let z:=fun y:SpaceModel=>actualAxisRepack.symm ((0:ℝ),y)
  have sp(y:SpaceModel):(actualAxisRepack (z y)).2=y:=
    congrArg Prod.snd (actualAxisRepack.apply_symm_apply ((0:ℝ),y))
  obtain ⟨gc,slot⟩:=metric ε ep
  let WD:=F.nativeSharp 1
  have Ps:WD.pressureAdmissible 0 u:=sol.2.2.1
  have zero:actualFillingCompactADMPhysicalResidual A' WD 0 u=0:=sol.2.2.2
  have fwd(b:Bool)(x:D)(xe:x∈(E b).source):x.val.2.val∈k.source ∧ E b x=k x.val.2.val:=
    ⟨sources ((Es b x).mp xe).1,Er b x⟩
  have frames(b:Bool)(p x:D)(xe:x∈(E b).source)(xp:x∈(A'.chart p).source):=
    c30rTod5_one_physical_outer_cartesian_reader_transfers_to_any_exactly_registered_old_solver_with_its_same_reference_gram
      N Qe W k (E b) (fwd b) x xe (Ep b x xe) old terminal (Gcart (E b x)) KS KI
      (by
        have y:E b x∈O:=by rw [←htgt b];exact (E b).map_source xe
        have la:S₁<‖E b x‖:=aa₁.trans ((show a<a₀ by dsimp only [a₀];linarith).trans y.1)
        have le:‖E b x‖≤9*ε/4:=y.2.le.trans (by linarith only [ep])
        have F₀:=slot (E b x) (lateO _ y)
        exact geom c pρ φ X L A R W P dom read install tags side Gg Gp pEq φEq small low high kind time gap scale polar
          old terminal (E b) (fwd b) x xe ((Es b x).mp xe).1 la (ap.trans ((show a<a₀ by dsimp only [a₀];linarith).trans y.1))
          le F₀.2.2.1 F₀.2.2.2.1)
      j Js A' F chart measured exactG p xp
  have nativeSign(x:D):=
    Z.physical_sign_and_frame W.one (i:=j x) ((C.chart (j x)).map_source (Js x))
  have static(x:D)(hx:x∉S true∪S false):
      |v x|≤B₀ ∨ let H:=WD.metricAt 0 x (actualFillingNativeADMRead x (A'.chart x x))
        H.det<0 ∧ H.transpose=H ∧ (H⁻¹) 0 0<0 ∧
        (∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀a b,actualFillingPair4 H a b=graphMinkowskiPair (L a) (L b)) ∧
        ∀i:Ix3,H i.succ 0=0:=by
    rcases off x hx with lo|⟨xs,xh⟩
    · exact Or.inl lo
    right
    let Y₀:=(A'.chart x) x
    let H₀:=WD.metricAt 0 x (actualFillingNativeADMRead x Y₀)
    have id:H₀=Z.actualTensor 1 (j x) (C.chart (j x) x):=
      ((F.nativeSharpReadsAllOriginalMetricSlots 1 0 x Y₀).trans (exactG x Y₀)).trans
        (congrArg (Z.actualTensor 1 (j x)) (congrArg (fun B:OpenPartialHomeomorph D SpaceModel=>B x) (chart x)))
    have price:=nativeSign x
    have clock:=W.actualOriginalClockIsTemporalOnTheWholePhysicalDouble old terminal (j x) x (Js x)
    change H₀.det<0 ∧ H₀.transpose=H₀ ∧ (H₀⁻¹) 0 0<0 ∧
      (∃E:SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀a b,actualFillingPair4 H₀ a b=graphMinkowskiPair (E a) (E b)) ∧
      ∀i:Ix3,H₀ i.succ 0=0
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [id];exact price.1
    · rw [id];exact price.2.1
    · rw [id];exact clock
    · rw [id];exact price.2.2
    by_cases strict:2*ε<‖k x.val.2.val‖
    · obtain ⟨geom,_,_⟩:=
        c30rTod5_every_actual_outer_harmonic_point_of_the_same_physical_cut_is_assigned_its_literal_cartesian_region_on_either_signed_page
          e l k log c X L A R side Gg Gp φEq x xs (nr _ xs) small low high
      have cap:∃j:Σi,J i,R.label j=l ∧ x∈R.physicalRoom (.cap j):=by
        rcases geom with raw|sw|last
        · have h:‖k x.val.2.val‖<ε:=raw.1
          exact False.elim ((strict.trans h).not_ge (by linarith only [ep]))
        · have h:‖k x.val.2.val‖≤2*ε:=sw.1.2
          exact False.elim (strict.not_ge h)
        · exact last.2
      obtain ⟨t,tl,xt⟩:=cap
      have source:x∈(C.chart (.inr t)).source:=(W.physicalRoomBook old terminal).atHome (.cap t) xt
      rw [id]
      exact c30rTod5_every_actual_stationary_room_of_the_pure_outer_cap_has_the_same_zero_time_space_mixing
        N Qe P W old terminal t (install t) (by rw [tl];exact kind) x xt source (j x) (Js x)
    · have eqr:‖k x.val.2.val‖=2*ε:=le_antisymm (le_of_not_gt strict) xh
      obtain ⟨⟨b',q'⟩,X'⟩:=x.property
      have enc:actualFillingDoubleIncl d b' q'=x:=Subtype.ext X'
      have eqQ:x.val.2=q':=by rw [←enc];rfl
      have out:k x.val.2.val∈O:=by
        change a₀<‖k x.val.2.val‖ ∧ ‖k x.val.2.val‖<17*ε/8
        rw [eqr]
        exact ⟨by dsimp only [a₀];linarith only [ar,late],by linarith only [ep]⟩
      have xe:x∈(E b').source:=enc ▸ (Eincl b' q' (eqQ ▸ xs) (eqQ ▸ out))
      have ry:‖E b' x‖=2*ε:=(congrArg norm (Er b' x)).trans eqr
      have yO:E b' x∈O:=by rw [←htgt b'];exact (E b').map_source xe
      have flat:Gcart (E b' x)=Flat:=(slot (E b' x) (lateO _ yO)).2.2.2.1 ry.ge
      obtain ⟨_,_,_,_,unit,eq⟩:=frames b' x x xe (A'.memSource x)
      exact c30rTod5_a_time_preserving_nonsingular_stationary_rechart_cannot_hide_any_native_shift_at_the_actual_static_outer_edge
        (Gcart (E b' x)) H₀ _ unit eq
        (fun i=>by rw [flat];simp [Flat,c30rTod5ActualTimeSpatialBlock,Fin.succ_ne_zero])
  let K₂:Set SpaceModel:={y|r₀≤‖y‖ ∧ ‖y‖≤2*ε}
  have kc₂:IsCompact K₂:=(isCompact_closedBall (0:SpaceModel) (2*ε)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun y hy=>by rw [mem_closedBall,dist_zero_right];exact hy.2)
  have KO:K₂⊆O:=fun y hy=>⟨(show a₀<r₀ by dsimp only [a₀];linarith only [ar]).trans_le hy.1,
    hy.2.trans_lt (by linarith only [ep])⟩
  have sub:Ann⊆K₂:=fun y hy=>⟨hy.1.le,(by simpa only [mem_ball,dist_zero_right] using hy.2 : ‖y‖<2*ε).le⟩
  have price:=c30rTod5_the_same_actual_old_harmonic_two_page_graph_with_its_true_weak_test_and_uniform_inverse_prices_pays_the_whole_outer_height
    A' WD 0 u v sol.1 vs he Ps zero E (actualFillingDoubleIncl d true q₀) ε r₀ B₀ ep br BP O K₂ Oo kc₂ w wc G z S
    (fun b=>(Sopen b).measurableSet) (fun b=>inter_subset_left) disj htgt wr rim loc Veq
    (fun y hy=>by rw [show G (z y)=Gcart y by change Gcart (actualAxisRepack (z y)).2=Gcart y;rw [sp]];exact (slot y (lateO y hy)).2.1)
    (fun y hy=>by rw [show G (z y)=Gcart y by change Gcart (actualAxisRepack (z y)).2=Gcart y;rw [sp]];exact (slot y (lateO y hy)).1)
    (by simp only [G,sp];exact fun i j=>(gc i j).mono (fun y hy=>lateO y hy))
    (fun b p x xe xp=>by simp only [G,sp];exact frames b p x xe xp) static
    α (1/2) 3 m₀ Mt ma J₀ αp (by norm_num) (by norm_num) m₀p Mtp map Jp Simage sub KO
    (fun y hy=>by
      simp only [G,sp]
      obtain ⟨_,_,_,_,inv,md,md',pn,pm,lp,mx,qf⟩:=slot y (lateO y (KO (sub hy)))
      exact ⟨inv,md,md',pn,pm,lp,mx,qf _⟩)
  let x:=actualFillingDoubleIncl d b q
  have ay:k q.val∈Ann:=⟨qr.1,by simpa only [mem_ball,dist_zero_right] using qr.2⟩
  have ox:k q.val∈O:=KO (sub ay)
  have xe:x∈(E b).source:=Eincl b q qs ox
  have eq:E b x=k q.val:=Er b x
  exact price b x xe (eq.symm ▸ ay)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_actual_old_solution_is_uniformly_bounded_on_its_real_far_annuli_by_one_fixed_compact_original_height
