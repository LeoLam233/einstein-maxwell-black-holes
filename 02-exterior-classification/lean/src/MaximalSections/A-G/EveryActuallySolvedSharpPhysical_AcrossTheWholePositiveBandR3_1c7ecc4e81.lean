import C30RTod5TheSameTrueSharpHarmonicHeightIsUniformOnItsRealTwoOuterPagesWithTheIndependentOldReferenceDensity
import C30RTod5EachRealHarmonicReceivingChartCarriesTheCurrentSharpTensorAndTheSeparateOriginalReferenceGramOfItsOwnSolverR2
import C30RTod5AllThreeTrueHarmonicOuterRegionsOfTheSameActualSharpDoubleReadOnePhysicalCartesianMetricForEveryPositiveParameter
import C30RTod5TheSameActualHarmonicSharpFamilyPaysAllOuterFluxPricesAndTheFastTrueInverseShiftForEveryLatePhysicalCutoffR4
import C30RTod5TheActualUncutCanonicalHarmonicMatrixHasItsOwnGenuineUniformCartesianDerivativeRatesBeforeChoosingAnyMaximalGraphR2
import C30RTod5TheTwoActualHarmonicPagesProduceTheirOneCommonContinuousTestHeightAndItsFixedCompactTransitionBeforeChoosingAnyLateDoubleR4
import C30RTod5TheSamePureCartesianOuterCapIsStaticInEveryActualStationaryChartOfEveryCanonicalParameterFilling
import C30RTod5TheTrueCartesianEndpointWithZeroShiftIsAlsoStaticInEveryActualOldStationarySolverFrame

namespace EMClassification.Tod4
open Set Filter Function Topology Metric Matrix MeasureTheory
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology Manifold ContDiff BoundedContinuousFunction BigOperators Matrix.Norms.Elementwise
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
/-- The actual maximal family has a common harmonic height bound
on its entire true outer annulus. Only the height on one previously
fixed physical compact set is used. The metric of the original
reference measure is read at one and the graph metric at its own
parameter. Neither the graph's pressure nor its slope is an input. -/
theorem c30rTod5_each_true_positive_parameter_solution_has_one_uniform_harmonic_height_from_its_original_fixed_compact_bound_on_both_real_pages
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (δ:ℝ)(dp:0<δ)(d1:δ≤1)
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
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R (Icc δ (1:ℝ)))
      (P:C30RTod5OriginalAngularCapSeed R (Icc δ (1:ℝ))),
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
      (∀s∈Icc δ (1:ℝ),∀j:J l,let n:=fun β:Ω=>(mark ((θ l j).symm β)).val
        ∀β∈(θ l j).target,DifferentiableAt ℝ n β ∧
        ∀r:ℝ,∀a d:ℝ×Ω,
          let E:=fderiv ℝ (fun w:ℝ×Ω=>w.1 • n w.2) (r,β)
          inner ℝ (E a) (E d)=a.1*d.1+r^2*P.γ ⟨l,j⟩ (s,β) a.2 d.2)→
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
      ∀(F:C30RTod5ActualSameFillingSharpFamily A')(s:ℝ),s∈Icc δ (1:ℝ)→∀(u:D→ᵇℝ),
      C30RTod5ActualNormalizedSharpZero F (actualFillingDoubleIncl d true q₀) s u→
      (∀q:K,u (actualFillingDoubleIncl d false q)=u (actualFillingDoubleIncl d true q))→
      (∀x y,F.G s x y=Z.actualTensor s (j x) y)→
      (∀p,ContMDiffOn CutModel CutModel ∞ (A'.chart p).symm (A'.chart p).target)→
      ∀B₀>0,(∀x:D,x.val.2.val∈Kstar→|u x|≤B₀)→
      ∀q:K,q.val∈(e l).source→‖k q.val‖∈Ioo r₀ (2*ε)→
        ∀b:Bool,|u (actualFillingDoubleIncl d b q)|≤bound B₀:=by
  classical
  letI : T2Space Q := t₂
  letI:=H.actualOrbitChartedSpace
  obtain ⟨S₁,geom⟩:=c30rTod5_all_three_actual_outer_regions_of_the_same_signed_sharp_filling_read_the_same_harmonic_cartesian_cutoff_tensor_at_each_physical_parameter
    N Qe unit qa qb qψ δ dp k eAF B AF Bp reader e θ l mark src angs
  obtain ⟨S₂,α,bb,m₀,Mt,ma,J₀,S₂p,SB,αp,bbp,m₀p,Mtp,map,Jp,metric⟩:=
    c30rTod5_the_actual_unit_harmonic_chart_itself_pays_the_true_physical_cutoff_flux_and_fast_inverse_shift_on_the_whole_positive_band
      N Qe unit qa qb qψ k eAF B AF δ dp d1
  have raw(i j:Ix4):=c30rTod5_the_same_original_sharp_cartesian_four_matrix_is_smooth_and_keeps_its_measured_uniform_spatial_derivative_rate_at_every_positive_order
    N Qe unit qa qb qψ k eAF B AF δ dp i j 1 (by decide)
  choose S₃ S₃p A₃ A₃p pay using raw
  let S₄:=∑i:Ix4,∑j:Ix4,S₃ i j
  have Sbound(i j:Ix4):S₃ i j≤S₄:=
    (Finset.single_le_sum (fun z _=>zero_le_one.trans (S₃p i z)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _=>Finset.sum_nonneg (fun z _=>zero_le_one.trans (S₃p a z))) (Finset.mem_univ i))
  obtain ⟨R₀,RB,RP,RD,KT,SE,KS,KI,CUT⟩:=AF
  let a:=max (max (max S₁ S₂) S₄) (Real.exp (book.start l))+1
  let r₀:=a+1
  have rise:max (max (max S₁ S₂) S₄) (Real.exp (book.start l))<a:=lt_add_one _
  have ab:max S₁ S₂<a:=((le_max_left _ _).trans (le_max_left _ _)).trans_lt rise
  have aa:S₂<a:=(le_max_right _ _).trans_lt ab
  have aa₁:S₁<a:=(le_max_left _ _).trans_lt ab
  have aa₄:S₄<a:=((le_max_right (max S₁ S₂) _).trans (le_max_left _ _)).trans_lt rise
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
  let bmax:=max 1 ((α+2*3)/bb)
  let dmax:=α+2*3*bmax
  let Emax:=(m₀/Real.sqrt dmax)*bb
  let Lmax:=3*Mt/ma*J₀
  let bound:=fun B₀=>B₀+2*(8/(3*((volume : Measure SpaceModel).real (ball (0:SpaceModel) 1))))*
    (bmax*graphUnitAreaPrice+Real.sqrt graphUnitAreaPrice*(Lmax*Real.sqrt (128*Real.pi)/Emax))
  refine ⟨r₀,K1,bound,br,Kc,?_⟩
  intro c pρ φ X L A R W P dom read install tags side Gg Gp pEq φEq atc anti ε late small low high kind time gap scale polar
    K d D C ms cs pcs sc μ bor old terminal q₀ j Js Z A' chart measured fin F s hs u sol even exactG he B₀ BP compactHeight q qs qr b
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
  let Rraw:=fun a:ℝ=>fun y:SpaceModel=>restMassActualNativeSpacetimeTensorPull V (c30rGlobalSharpTensor Qe a) (restTimeWrittenSlice 0 y)
  let Flat:=c30rTod5CanonicalUnitOuterCartesianModel
  let χ:=fun y:SpaceModel=>Real.smoothTransition ((‖y‖-ε)/ε)
  let Gcart:=fun a:ℝ=>fun y:SpaceModel=>c30rTod5GenuineNativeTemporalCutoff (Rraw a y) (Flat a) (χ y)
  let G:Cov2:=fun z=>Gcart s (actualAxisRepack z).2
  let z:=fun y:SpaceModel=>actualAxisRepack.symm ((0:ℝ),y)
  have sp(y:SpaceModel):(actualAxisRepack (z y)).2=y:=
    congrArg Prod.snd (actualAxisRepack.apply_symm_apply ((0:ℝ),y))
  have one:(1:ℝ)∈Icc δ 1:=⟨d1,le_rfl⟩
  have gc(a':ℝ)(ha':a'∈Icc δ 1)(i j:Ix4):ContDiffOn ℝ ∞ (fun y=>Gcart a' y i j) O:=by
    have pos(y:SpaceModel)(hy:y∈O):0<‖y‖:=(zero_lt_one.trans_le S₂p).trans (lateO y hy)
    have normS:ContDiffOn ℝ ∞ (fun y:SpaceModel=>‖y‖) O:=
      fun y hy=>(contDiffAt_norm ℝ (ne_zero_of_norm_ne_zero (pos y hy).ne')).contDiffWithinAt
    have cS:ContDiffOn ℝ ∞ χ O:=
      Real.smoothTransition.contDiff.comp_contDiffOn ((normS.sub contDiffOn_const).div_const _)
    have rawS(i j:Ix4):ContDiffOn ℝ ∞ (fun y=>Rraw a' y i j) O:=
      (pay i j a' ha').1.mono (fun y hy=>
        (Sbound i j).trans_lt (aa₄.trans ((show a<a₀ by dsimp only [a₀];linarith only [ar]).trans hy.1)))
    have data:=fun y hy=>metric a' ha' ε ep y (lateO y hy)
    have md:=c30rTod5_the_actual_cartesian_cap_model_has_its_true_affine_time_and_complete_lorentz_sign_at_each_positive_parameter a' (dp.trans_le ha'.1)
    exact c30rTod5_the_same_true_end_switch_is_smooth_in_all_parameters_and_all_written_columns
      O (Rraw a') (fun _=>Flat a') χ cS rawS (fun _ _=>contDiffOn_const)
      (fun y hy=>(data y hy).1.ne) (fun _ _=>md.1.ne) (fun y hy=>(data y hy).2.1) (fun _ _=>md.2.2.1) i j
  let ref:=fun (_:Bool)(y:SpaceModel)=>actualFillingAdaptedSpatialMetric (Gcart 1 y)
  have refC(b:Bool):ContinuousOn (ref b) (E b).target:=by
    rw [htgt b]
    exact continuousOn_pi.mpr (fun i=>continuousOn_pi.mpr (fun j=>(gc 1 one i.succ j.succ).continuousOn))
  let WD:=F.nativeSharp s
  have Ps:WD.pressureAdmissible 0 u:=sol.2.2.1
  have zero:actualFillingCompactADMPhysicalResidual A' WD 0 u=0:=sol.2.2.2
  have fwd(b:Bool)(x:D)(xe:x∈(E b).source):x.val.2.val∈k.source ∧ E b x=k x.val.2.val:=
    ⟨sources ((Es b x).mp xe).1,Er b x⟩
  have home(b:Bool)(x:D)(xe:x∈(E b).source)(s':ℝ)(hs':s'∈Icc δ (1:ℝ)):
      ∃i:C30RTod5SignedFillIndex H (Σ i,J i),x∈(C.chart i).source ∧
        ∃f:SpaceModel→SpaceModel,DifferentiableAt ℝ f (C.chart i x) ∧
          (E b)∘(C.chart i).symm=ᶠ[𝓝 (C.chart i x)] f ∧
          let Jf:=actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ f (C.chart i x)))
          Z.actualTensor s' i (C.chart i x)=Jf.transpose * Gcart s' (E b x) * Jf:=by
    have y:E b x∈O:=by rw [←htgt b];exact (E b).map_source xe
    have la:S₁<‖E b x‖:=aa₁.trans ((show a<a₀ by dsimp only [a₀];linarith only [ar]).trans y.1)
    have le:‖E b x‖≤9*ε/4:=y.2.le.trans (by linarith only [ep])
    have d:=metric s' hs' ε ep (E b x) (lateO _ y)
    exact geom c pρ φ X L A R W P s' hs' hs' dom read install tags side Gg Gp pEq φEq small low high kind time gap scale (polar s' hs')
      old terminal (E b) (fwd b) x xe ((Es b x).mp xe).1 la
      (ap.trans ((show a<a₀ by dsimp only [a₀];linarith only [ar]).trans y.1)) le d.2.2.2.2.1 d.2.2.2.2.2.1
  have frames(b:Bool)(p x:D)(xe:x∈(E b).source)(xp:x∈(A'.chart p).source):=
    c30rTod5_the_actual_sharp_solver_and_its_original_reference_atlas_have_their_two_distinct_cartesian_matrix_readings_in_same_receiver
      N Qe W k (E b) (fwd b) x xe (Ep b x xe) old terminal (Gcart s (E b x)) (Gcart 1 (E b x)) s hs
      KS KI (home b x xe s hs) (home b x xe 1 one) j Js A' F chart measured exactG p xp
  have nativeSign(x:D):=
    Z.physical_sign_and_frame hs (i:=j x) ((C.chart (j x)).map_source (Js x))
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
    have id:H₀=Z.actualTensor s (j x) (C.chart (j x) x):=
      ((F.nativeSharpReadsAllOriginalMetricSlots s 0 x Y₀).trans (exactG x Y₀)).trans
        (congrArg (Z.actualTensor s (j x)) (congrArg (fun B:OpenPartialHomeomorph D SpaceModel=>B x) (chart x)))
    have price:=nativeSign x
    obtain ⟨geomx,_,dEq⟩:=
      c30rTod5_every_actual_outer_harmonic_point_of_the_same_physical_cut_is_assigned_its_literal_cartesian_region_on_either_signed_page
        e l k log c X L A R side Gg Gp φEq x xs (nr _ xs) small low high
    have dmax:d x.val.2≤R.lo l:=by
      change X.radius x.val.2.val≤R.lo l
      rw [low,dEq]
      have rad : 3*ε-‖k x.val.2.val‖ ≤ ε := by linarith only [xh]
      change min 1 (Gg*(3*ε-‖k x.val.2.val‖)) ≤ Gg*ε
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left rad Gp.le)
    have zone:x∈R.actualTemporalEndZone:=mem_iUnion.mpr
      ⟨l,side.symm ▸ xs,dmax.trans_lt ((R.loLtHi l).trans (R.hiLtOpen l))⟩
    have clock:=W.actualClockInTheWholeRealTemporalBuffer old terminal s hs (j x) x (Js x) zone
    change H₀.det<0 ∧ H₀.transpose=H₀ ∧ (H₀⁻¹) 0 0<0 ∧
      (∃E:SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀a b,actualFillingPair4 H₀ a b=graphMinkowskiPair (E a) (E b)) ∧
      ∀i:Ix3,H₀ i.succ 0=0
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [id];exact price.1
    · rw [id];exact price.2.1
    · rw [id];exact clock
    · rw [id];exact price.2.2
    by_cases strict:2*ε<‖k x.val.2.val‖
    · have cap:∃j:Σi,J i,R.label j=l ∧ x∈R.physicalRoom (.cap j):=by
        rcases geomx with raw|sw|last
        · have h:‖k x.val.2.val‖<ε:=raw.1
          exact False.elim ((strict.trans h).not_ge (by linarith only [ep]))
        · have h:‖k x.val.2.val‖≤2*ε:=sw.1.2
          exact False.elim (strict.not_ge h)
        · exact last.2
      obtain ⟨t,tl,xt⟩:=cap
      have source:x∈(C.chart (.inr t)).source:=(W.physicalRoomBook old terminal).atHome (.cap t) xt
      rw [id]
      exact c30rTod5_the_same_actual_pure_outer_cap_has_zero_time_space_mixing_in_every_native_chart_at_each_physical_parameter
        N Qe P W s hs old terminal t (install t) (by rw [tl];exact kind) x xt source (j x) (Js x)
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
      have flat:Gcart s (E b' x)=Flat s:=(metric s hs ε ep (E b' x) (lateO _ yO)).2.2.2.2.2.1 ry.ge
      obtain ⟨_,_,_,_,unit,eq⟩:=frames b' x x xe (A'.memSource x)
      exact c30rTod5_a_time_preserving_nonsingular_stationary_rechart_cannot_hide_any_native_shift_at_the_actual_static_outer_edge
        (Gcart s (E b' x)) H₀ _ unit eq
        (fun i=>by rw [flat];simp [Flat,c30rTod5CanonicalUnitOuterCartesianModel,c30rTod5ActualTimeSpatialBlock,Fin.succ_ne_zero])
  let K₂:Set SpaceModel:={y|r₀≤‖y‖ ∧ ‖y‖≤2*ε}
  have kc₂:IsCompact K₂:=(isCompact_closedBall (0:SpaceModel) (2*ε)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun y hy=>by rw [mem_closedBall,dist_zero_right];exact hy.2)
  have KO:K₂⊆O:=fun y hy=>⟨(show a₀<r₀ by dsimp only [a₀];linarith only [ar]).trans_le hy.1,
    hy.2.trans_lt (by linarith only [ep])⟩
  have sub:Ann⊆K₂:=fun y hy=>⟨hy.1.le,(by simpa only [mem_ball,dist_zero_right] using hy.2 : ‖y‖<2*ε).le⟩
  have arb:=c30rTod5_the_same_deformed_outer_graph_and_its_original_reference_volume_pay_the_uniform_physical_cartesian_height
    A' WD 0 u v sol.1 vs he Ps zero E (actualFillingDoubleIncl d true q₀) ε r₀ B₀ ep br BP O K₂ Oo kc₂ w wc G z S
    (fun b=>(Sopen b).measurableSet) (fun b=>inter_subset_left) disj htgt wr rim loc Veq
    (fun y hy=>by simp only [G,sp];exact (metric s hs ε ep y (lateO y hy)).2.2.2.1)
    (fun y hy=>by simp only [G,sp];exact (metric s hs ε ep y (lateO y hy)).2.2.1)
    (by simp only [G,sp];exact gc s hs) ref refC
    (fun b p x xe xp=>by simp only [G,sp];exact frames b p x xe xp) static
    α bb 3 m₀ Mt ma J₀ αp bbp (by norm_num) m₀p Mtp map Jp Simage sub KO
    (fun y hy=>by
      simp only [G,sp]
      obtain ⟨_,_,_,_,_,_,inv,md,md',pn,pm,lp,mx,qf⟩:=metric s hs ε ep y (lateO y (KO (sub hy)))
      exact ⟨inv,md,md',pn,pm,lp,mx,qf _⟩)
  let x:=actualFillingDoubleIncl d b q
  have ay:k q.val∈Ann:=⟨qr.1,by simpa only [mem_ball,dist_zero_right] using qr.2⟩
  have ox:k q.val∈O:=KO (sub ay)
  have xe:x∈(E b).source:=Eincl b q qs ox
  have eq:E b x=k q.val:=Er b x
  exact arb b x xe (eq.symm ▸ ay)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_each_true_positive_parameter_solution_has_one_uniform_harmonic_height_from_its_original_fixed_compact_bound_on_both_real_pages
