import C30RTod5TheSameLateOriginalDoubleContainsBothExactHarmonicCartesianPagesUpToAnyGenuineUnroundedBufferRadius
import C30RTod5TheSameEvenOldHeightUsesOneAndTheSamePhysicalCartesianFunctionOnTheTwoActualHarmonicAnnuliR2
import C30RTod5TheSameSolvedOldExteriorHeightChoosesItsOwnSmoothPaddedTestBetweenTwoFixedGenuinePhysicalTailsR2
import C30RTod5TheLiteralOriginalFarRadiusThisSameCutSelectsTheClosedOuterTestAndItsFixedCompactTransitionBandR2
import C30RTod5TheOriginalFarDepthOnTheSamePhysicalDoubleSuppliesItsOwnSmoothPaddedTestWithoutAnArtificialSeamR3

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
variable {Q I:Type*}[TopologicalSpace Q][T2Space Q][Fintype I]
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]

set_option maxHeartbeats 0 in
/-- The smooth clipped test is formed from the actual old graph.
Its transition is uniformly on one fixed compact of the quotient,
and the two true harmonic pages use one and the same height. -/
theorem c30rTod5_the_actual_two_outer_pages_have_one_smooth_native_padded_test_and_one_continuous_cartesian_height_after_the_fixed_original_compact_transition
    (C:ActualGraphNativeLogClockCollars Q I)(e:∀j,OpenPartialHomeomorph Q (ℝ×Y j))(i:I)
    (sep:Pairwise (Disjoint on (fun j=>(e j).source)))
    (k:OpenPartialHomeomorph Q SpaceModel)
    (eq:(C.room i:Set Q)=(e i).source)(depth:C.depth i=fun q=>(e i q).1)
    (src:(e i).source⊆k.source)(log:∀q∈(e i).source,(e i q).1=Real.log ‖k q‖)
    (a b:ℝ)(ap:0<a)(ab:a<b)(hc:C.start i≤Real.log ((a+b)/2))
    (positive:∀q∈(e i).source,0<‖k q‖)
    (cofinal:∀y:SpaceModel,a<‖y‖→y∈k.target ∧ k.symm y∈(e i).source):
    ∃K:Set Q,IsCompact K ∧
    ∀(c:I→ℝ)(φ:I→ℝ→ℝ)(X:C30RTod5SamePhysicalCutRadius e c φ)
      (atc:φ i (c i)=0)(anti:StrictAnti (φ i))
      (x₀:c30rTod5SameOriginalCut e c)(ε:ℝ)(ep:0<ε)(bb:b<2*ε)(late:9*ε/4≤Real.exp (c i)),
    let K₀:=c30rTod5SameOriginalCut e c
    let d:K₀→ℝ:=X.radius∘Subtype.val
    let D:=ActualFillingDouble d
    ∀[ChartedSpace SpaceModel D][IsManifold CutModel ∞ D][CompactSpace D][SecondCountableTopology D],
    ∀(u:D→ℝ)(us:ContMDiff CutModel RModel ∞ u)
      (even:∀q:K₀,u (actualFillingDoubleIncl d false q)=u (actualFillingDoubleIncl d true q))
      (B:ℝ)(Bp:0<B)(bound:∀x:D,x.val.2.val∈K→|u x|≤B),
    let a₀:=(a+b)/2
    let O:Set SpaceModel:={y|a₀<‖y‖ ∧ ‖y‖<17*ε/8}
    let Ann:Set SpaceModel:={y|b<‖y‖}∩ball (0:SpaceModel) (2*ε)
    ∃(E:Bool→OpenPartialHomeomorph D SpaceModel)(v:D→ℝ)(w:SpaceModel→ℝ),
      (∀q x,x∈(E q).source↔
        x.val.2.val∈(e i).source ∧ k x.val.2.val∈O ∧ actualFillingDoubleOpenSide d q x) ∧
      (∀q,(E q).target=O) ∧ (∀q x,E q x=k x.val.2.val) ∧
      (∀q (x:K₀),x.val∈(e i).source→k x.val∈O→actualFillingDoubleIncl d q x∈(E q).source) ∧
      (∀q x,x∈(E q).source→0<d x.val.2) ∧
      ContMDiff CutModel RModel ∞ v ∧ Continuous w ∧
      (∀q x,x∈(E q).source→u∘(E q).symm=ᶠ[𝓝 (E q x)] w) ∧
      (∀x,|v x|≤B ∨ v=ᶠ[𝓝 x] u) ∧ (∀y,‖y‖=b→|w y|≤B) ∧
      let S:=fun q=>(E q).source∩(E q) ⁻¹' Ann
      Disjoint (S true) (S false) ∧ (∀q,IsOpen (S q)) ∧
      (∀q,(E q) '' (S q)=Ann) ∧ (∀q x,x∈S q→v x=u x) ∧
      (∀x,x∉S true∪S false→|v x|≤B ∨ x.val.2.val∈(e i).source ∧ 2*ε≤‖k x.val.2.val‖):=by
  classical
  let K:Set Q:=k.symm '' {y:SpaceModel|(a+b)/2≤‖y‖ ∧ ‖y‖≤b}
  have Kc:IsCompact K:=by
    apply IsCompact.image_of_continuousOn
    · exact (isCompact_closedBall (0:SpaceModel) b).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun y hy=>by rw [mem_closedBall,dist_zero_right];exact hy.2)
    · apply k.continuousOn_symm.mono
      intro y hy
      exact (cofinal y ((show a<(a+b)/2 by linarith).trans_le hy.1)).1
  refine ⟨K,Kc,?_⟩
  intro c φ X atc anti x₀ ε ep bb late K₀ d D ch man compact second u us even B Bp bound a₀ O Ann
  have ha:a<a₀:=by dsimp only [a₀];linarith
  have hb:a₀<b:=by dsimp only [a₀];linarith
  have pa:0<a₀:=ap.trans ha
  have E17:17*ε/8≤Real.exp (c i):=(show 17*ε/8≤9*ε/4 by linarith).trans late
  obtain ⟨E,Es,Et,Er,Einv,Eincl,Eread⟩:=
    c30rTod5_one_actual_late_original_outer_cut_has_its_two_physical_harmonic_annuli_up_to_an_arbitrary_smaller_buffer_radius
      e i sep k src log a₀ pa (fun y hy=>cofinal y (ha.trans hy)) c φ X atc anti x₀ (17*ε/8) E17
  obtain ⟨F,Fs,Ft,Fr,_,Fincl,_⟩:=
    c30rTod5_one_actual_late_original_outer_cut_has_its_two_physical_harmonic_annuli_up_to_an_arbitrary_smaller_buffer_radius
      e i sep k src log a ap cofinal c φ X atc anti x₀ (9*ε/4) late
  let V:Set SpaceModel:={y|a<‖y‖ ∧ ‖y‖<9*ε/4}
  let K₁:Set SpaceModel:={y|a₀≤‖y‖ ∧ ‖y‖≤17*ε/8}
  have KC:IsClosed K₁:=(isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have sub:K₁⊆V:=fun y hy=>⟨ha.trans_le hy.1,hy.2.trans_lt (by linarith)⟩
  let w₀:=u∘(F true).symm
  have wC:ContinuousOn w₀ K₁:=us.continuous.comp_continuousOn ((F true).continuousOn_symm.mono
    (fun y hy=> (Ft true).symm ▸ sub hy))
  obtain ⟨w,wc,wEq,wNear⟩:=
    c30rTod5_one_continuous_extension_of_the_same_cartesian_old_height_preserves_its_entire_interior_germ K₁ KC w₀ wC
  have Et' (b:Bool):(E b).target=O:=Et b
  have OO:IsOpen O:=by rw [←Et' true];exact (E true).open_target
  have Osub:O⊆K₁:=fun y hy=>⟨hy.1.le,hy.2.le⟩
  have OOv:O⊆V:=Osub.trans sub
  have diff(q:Bool)(x:D)(hx:x∈(E q).source):x∈(F q).source:=by
    obtain ⟨⟨xx,lo,hi⟩,side⟩:=(Es q x).mp hx
    exact (Fs q x).mpr ⟨⟨xx,ha.trans lo,hi.trans (by linarith)⟩,side⟩
  have eqInv(q:Bool)(y:SpaceModel)(hy:y∈O):(E q).symm y=(F q).symm y:=by
    let x:=(E q).symm y
    have yt:y∈(E q).target:=(Et' q).symm ▸ hy
    have xe:x∈(E q).source:=(E q).map_target yt
    have eq:F q x=y:=(Fr q x).trans ((Er q x).symm.trans ((E q).right_inv yt))
    calc
      (E q).symm y=x:=rfl
      _=(F q).symm (F q x):=((F q).left_inv (diff q x xe)).symm
      _=(F q).symm y:=congrArg (F q).symm eq
  obtain ⟨fheight,_,apart₀⟩:=
    c30rTod5_the_two_actual_harmonic_page_receivers_read_the_same_original_even_height_on_their_whole_open_annulus
      (Subtype.val:K₀→Q) k F V _ Fs Ft Fr Fincl u even
  have same(q:Bool)(x:D)(xe:x∈(E q).source):u∘(E q).symm=ᶠ[𝓝 (E q x)] w:=by
    have y:E q x∈O:=Et' q ▸ (E q).map_source xe
    have eq:u∘(E q).symm=ᶠ[𝓝 (E q x)]u∘(F q).symm:=
      (OO.eventually_mem y).mono (fun t ht=>congrArg u (eqInv q t ht))
    exact eq.trans ((fheight q _ (OOv y)).trans (wNear _ (interior_maximal Osub OO y)).symm)
  let q:D→Q:=fun x=>x.val.2.val
  have qC:Continuous q:=continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  let U:Set D:={x|q x∈(e i).source ∧ a₀<‖k (q x)‖}
  let Closed:Set D:={x|q x∈(e i).source ∧ b≤‖k (q x)‖}
  obtain ⟨uo,co,uoC,_⟩:=
    c30rTod5_the_read_harmonic_radius_and_the_same_actual_log_end_own_their_open_closed_and_fixed_compact_cutoff_sets
      C i (e i) k eq depth src log a a₀ b ap ha hb positive (hc.trans (Real.log_le_log pa hb.le)) (fun y hy=>(cofinal y hy).1) q qC
  have Kn(kx:D)(hh:kx∈U\Closed):q kx∈K:=by
    refine ⟨k (q kx),⟨hh.1.2.le,?_⟩, k.left_inv (src hh.1.1)⟩
    exact le_of_lt (lt_of_not_ge (fun h=>hh.2 ⟨hh.1.1,h⟩))
  have bp:0<b:=pa.trans hb
  have turn(x:D)(xe:q x∈(e i).source)(hx:(e i (q x)).1∈Icc (Real.log a₀) (Real.log b)):
      |u x|≤B:=by
    rw [log (q x) xe] at hx
    exact bound x ⟨k (q x),⟨(Real.log_le_log_iff pa (positive _ xe)).mp hx.1,
      (Real.log_le_log_iff (positive _ xe) bp).mp hx.2⟩,k.left_inv (src xe)⟩
  obtain ⟨v,vs,on',low,loc⟩:=
    (show ∃(v:D→ℝ),ContMDiff CutModel RModel ∞ v ∧
      (∀x,q x∈(e i).source→Real.log b≤(e i (q x)).1→v=ᶠ[𝓝 x]u) ∧
      (∀x,q x∉(e i).source ∨ (e i (q x)).1<Real.log b→|v x|≤B) ∧
      ∀x,|v x|≤B ∨ v=ᶠ[𝓝 x]u from
      c30rTod5_two_literal_original_depths_give_one_smooth_padded_outer_test_height_on_the_same_actual_filling
        C i (e i) eq depth q qC (Real.log a₀) (Real.log b) hc (Real.log_lt_log pa hb) u us B Bp.le turn)
  have onCut(x:D)(hx:x∈Closed):v=ᶠ[𝓝 x]u:=on' x hx.1 (by rw [log (q x) hx.1];exact Real.log_le_log bp hx.2)
  have closeK(x:D)(hx:x∉Closed):|v x|≤B:=by
    by_cases xe:q x∈(e i).source
    · exact low x (Or.inr (by rw [log (q x) xe];exact Real.log_lt_log (positive _ xe) (lt_of_not_ge (fun h=>hx ⟨xe,h⟩))))
    · exact low x (Or.inl xe)
  let S:=fun b'=>(E b').source∩(E b') ⁻¹' Ann
  have AnnSub:Ann⊆O:=by
    intro y hy
    refine ⟨hb.trans hy.1,?_⟩
    have m:‖y‖<2*ε:=by simpa only [mem_ball,dist_zero_right] using hy.2
    exact m.trans (by linarith)
  have round(y:SpaceModel)(hy:‖y‖=b):|w y|≤B:=by
    have yo:y∈O:=⟨hy.symm ▸ hb,hy.symm ▸ (bb.trans (by linarith))⟩
    have yt:y∈(E true).target:=(Et' true).symm ▸ yo
    let x:=(E true).symm y
    have xe:x∈(E true).source:=(E true).map_target yt
    have ey:E true x=y:=(E true).right_inv yt
    have p:((u∘(E true).symm) y)=w y:=by rw [←ey];exact (same true x xe).eq_of_nhds
    have ex:x.val.2.val∈(e i).source:=((Es true x).mp xe).1.1
    have xy:k (q x)=y:=(Er true x).symm.trans ey
    rw [←p]
    exact bound x ⟨y,⟨hy.symm ▸ hb.le,hy.le⟩,by rw [←xy,k.left_inv (src ex)]⟩
  refine ⟨E,v,w,?_,Et',Er,?_,?_,vs,wc,same,loc,round,?_⟩
  · intro b x
    constructor
    · rintro h
      obtain ⟨⟨m,l,u⟩,side⟩:=(Es b x).mp h
      exact ⟨m,⟨l,u⟩,side⟩
    · rintro ⟨m,⟨l,u⟩,side⟩
      exact (Es b x).mpr ⟨⟨m,l,u⟩,side⟩
  · intro b x ex ox
    exact (Eincl b x ⟨ex,ox⟩).1
  · intro b x xe
    have xE:=((Es b x).mp xe).1
    have data:=Eread x.val.2.val xE
    have pp:0<φ i ((e i x.val.2.val).1):=atc ▸ anti data.1
    change 0<X.radius x.val.2.val
    rw [data.2,←log _ xE.1]
    exact lt_min zero_lt_one pp
  · refine ⟨Set.disjoint_left.mpr (fun x a b=>Set.disjoint_left.mp apart₀ (diff _ _ a.1) (diff _ _ b.1)),
      ?_,?_,?_,?_⟩
    · intro b'
      have ao:IsOpen Ann:=(isOpen_lt continuous_const continuous_norm).inter isOpen_ball
      exact (E b').continuousOn.isOpen_inter_preimage (E b').open_source ao
    · intro b'
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hx.2
      · intro hy
        have yt:y∈(E b').target:=(Et' b').symm ▸ AnnSub hy
        refine ⟨(E b').symm y,⟨(E b').map_target yt,?_⟩,(E b').right_inv yt⟩
        change E b' ((E b').symm y)∈Ann
        rwa [(E b').right_inv yt]
    · intro b' x hh
      have srcx:=((Es b' x).mp hh.1).1.1
      have lateX:b≤‖k (q x)‖:=by
        have hx:b<‖E b' x‖:=hh.2.1
        exact (by rw [Er b' x] at hx;exact hx.le)
      exact (onCut x ⟨srcx,lateX⟩).eq_of_nhds
    · intro x hx
      by_cases xC:x∈Closed
      · by_cases L:2*ε≤‖k (q x)‖
        · exact Or.inr ⟨xC.1,L⟩
        · by_cases eqk:‖k (q x)‖=b
          · left
            rw [(onCut x xC).eq_of_nhds]
            apply bound x
            exact ⟨k (q x),⟨by rw [eqk];exact hb.le,eqk.le⟩,k.left_inv (src xC.1)⟩
          · exfalso
            obtain ⟨⟨t,z⟩,J⟩:=x.property
            have xz:actualFillingDoubleIncl d t z=x:=Subtype.ext J
            have readQ:q x=z.val:=by rw [←xz];rfl
            have zE: z.val∈(e i).source:=readQ ▸ xC.1
            have zr:k z.val∈O:=readQ ▸ (show k (q x)∈O from
              ⟨hb.trans_le xC.2,(lt_of_not_ge L).trans (by linarith)⟩)
            have ex:x∈(E t).source:=xz ▸ (Eincl t z ⟨zE,zr⟩).1
            have ea:E t x∈Ann:=by
              rw [Er t x]
              exact ⟨lt_of_le_of_ne xC.2 (Ne.symm eqk),by simpa only [mem_ball,dist_zero_right] using lt_of_not_ge L⟩
            have Xx:x∈S t:=⟨ex,ea⟩
            cases t
            · exact hx (Or.inr Xx)
            · exact hx (Or.inl Xx)
      · exact Or.inl (closeK x xC)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_two_outer_pages_have_one_smooth_native_padded_test_and_one_continuous_cartesian_height_after_the_fixed_original_compact_transition
