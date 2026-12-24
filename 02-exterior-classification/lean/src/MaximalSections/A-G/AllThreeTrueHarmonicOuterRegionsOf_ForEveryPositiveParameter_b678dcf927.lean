import C30RTod5EveryTrueBufferedHarmonicCartesianEventOfOneOldDoubleHasOneIdenticalInstalledMetricAcrossTheThreePhysicalRegionsOnBothPagesR4
import C30RTod5EveryTrueRetainedOuterPointHasTheWholeCanonicalSharpCartesianTensorInItsSameOriginalTimeAndHarmonicInverse
import C30RTod5TheEntireActualPositiveSwitchReadsIdenticalHarmonicCartesianCoordinatesAndAllSixteenInstalledNonlinearCutoffSlotsOnBothPages
import C30RTod5EveryActualPositiveParameterUnroundedPureOuterBufferReadsItsOriginalHarmonicCoordinatesAndItsWholeCartesianMetricOnBothPages

namespace EMClassification.Tod4
open Set Filter Function Matrix Topology
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
variable {M U I:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace U][ChartedSpace SpaceModel U][IsManifold STModel ∞ M][IsManifold CutModel ∞ U][Fintype I]
  {H:ClassificationInput (M:=M) (S:=U)}{τ:ℝ}
local notation "Q" => (C30RBase H)
variable {Y:I→Type*}[∀i,TopologicalSpace (Y i)]{J:I→Type*}

set_option maxHeartbeats 0 in
/-- A single genuine Cartesian metric represents the original
uncut part, the closed nonlinear switch, and the genuine unrounded
buffer, in the correct actual signed old solver room at all points
on both pages. No artificial extension of the metric is installed. -/
theorem c30rTod5_all_three_actual_outer_regions_of_the_same_signed_sharp_filling_read_the_same_harmonic_cartesian_cutoff_tensor_at_each_physical_parameter
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)(δ:ℝ)(dp:0<δ)
    (k:OpenPartialHomeomorph Q SpaceModel)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(B:ℝ)
    (AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF B)(Bp:0<B)
    (reader:∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(θ:∀i,J i→OpenPartialHomeomorph (Y i) Ω)
    (l:I)(mark:Y l→ActualEndUnitSphere)(src:(e l).source=eAF.source)
    (angs:∀q,((e l) q).1=(eAF q).1 ∧ mark ((e l) q).2=(eAF q).2) :
    ∃S:ℝ,
    ∀(c:I→ℝ)(p:I→OpenPartialHomeomorph ℝ ℝ)(φ:I→ℝ→ℝ)
      (X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]SpaceModel)
      (A:ActualFillingOriginalInteriorAndTerminalCharts
        (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q (Σi,J i) Ω)
      (R:C30RTod5ActualSameTruncationShellRoster A L I){S₀:Set ℝ}
      (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R S₀)(P:C30RTod5OriginalAngularCapSeed R S₀)
      (s:ℝ)(hs:s∈S₀)(band:s∈Icc δ (1:ℝ)),
      (∀j,(A.terminal j).source=Subtype.val ⁻¹' (c30rTod5PhysicalRimChart e p θ j).source)→
      (∀j q,q∈(A.terminal j).source→((A.terminal j q).1.val,(A.terminal j q).2)=c30rTod5PhysicalRimChart e p θ j q.val)→
      (∀j,W.model j=P.producesIntrinsicCaps.writtenModel j)→
      R.label=Sigma.fst→R.side l=Subtype.val ⁻¹' (e l).source→
      ∀(g:ℝ),0<g→(∀x,p l x=g*(Real.exp (c l)-Real.exp x))→
      (∀x,φ l x=g*(Real.exp (c l)-Real.exp x))→
      let ε:=c30rTod5OriginalRatioScale true (c l)
      (2*g*ε<1)→R.lo l=g*ε→R.hi l=2*g*ε→
      P.kind l=.asymptoticallyFlat→P.timeUnits l=N.a→P.gapUnits l=g→P.scale l=ε→
      (∀j:J l,let n:=fun β:Ω=>(mark ((θ l j).symm β)).val
        ∀β∈(θ l j).target,DifferentiableAt ℝ n β ∧
        ∀r:ℝ,∀a d:ℝ×Ω,
          let E:=fderiv ℝ (fun w:ℝ×Ω=>w.1 • n w.2) (r,β)
          inner ℝ (E a) (E d)=a.1*d.1+r^2*P.γ ⟨l,j⟩ (s,β) a.2 d.2)→
      let D:=ActualFillingDouble (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q))
      ∀ (old:Bool×Q)(terminal:Σi,J i)(cart:OpenPartialHomeomorph D SpaceModel)
        (forward:∀x∈cart.source,x.val.2.val∈k.source ∧ cart x=k x.val.2.val),
      ∀(x:D),x∈cart.source→x.val.2.val∈(e l).source→S<‖cart x‖→0<‖cart x‖→‖cart x‖≤9*ε/4→
      let C:=A.closedWrittenDoubleCover.repackNative L
      let Z:=W.actualWholePhysicalFill old terminal
      let V:=fun z:SpaceTimeModel=>(restMassActualProductChartRead N.product k 1 z).val
      let G₀:=restMassActualNativeSpacetimeTensorPull V (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice 0 (cart x))
      let M:=c30rTod5CanonicalUnitOuterCartesianModel s
      let χ:=Real.smoothTransition ((‖cart x‖-ε)/ε)
      let G:=c30rTod5GenuineNativeTemporalCutoff G₀ M χ
      (‖cart x‖≤ε→G=G₀)→(2*ε≤‖cart x‖→G=M)→
      ∃i:C30RTod5SignedFillIndex H (Σi,J i), x∈(C.chart i).source ∧
        ∃P:SpaceModel→SpaceModel,DifferentiableAt ℝ P (C.chart i x) ∧
        cart∘(C.chart i).symm=ᶠ[𝓝 (C.chart i x)] P ∧
        let E:=actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ P (C.chart i x)))
        Z.actualTensor s i (C.chart i x)=E.transpose*G*E:=by
  let A₀:=AF
  obtain ⟨R₀,rb,rp,rc,kt,es,ks,ki,cut⟩:=AF
  obtain ⟨S,applySwitch⟩:=
    c30rTod5_one_original_radius_pays_the_full_installed_sharp_cartesian_switch_and_its_actual_spatial_inverse_on_both_pages
      N Qe unit qa qb qψ δ dp k eAF B A₀ Bp reader e θ
  refine ⟨S,?_⟩
  intro c p φ X L A R S₀ W P s hs band dom read install labels side g gp pshape φshape ε small low high kind time gap scale polar D old terminal cart forward x xe ex late rx bound C Z V G₀ M χ G left right
  have readR(q:Q)(hq:q∈(e l).source):(e l q).1=Real.log ‖k q‖:=
    (angs q).1.trans (reader q (src ▸ hq)).1
  have rr:‖cart x‖=‖k x.val.2.val‖:=congrArg norm (forward x xe).2
  have ep:0<ε:=by change 0<Real.exp (c l)/3;positivity
  obtain ⟨caseP,cutWeight,dR⟩:=
    c30rTod5_every_actual_outer_harmonic_point_of_the_same_physical_cut_is_assigned_its_literal_cartesian_region_on_either_signed_page
      e l k readR c X L A R side g gp φshape x ex (rr ▸ rx) small low high
  let WR:=W.physicalRoomBook old terminal
  rcases caseP with ⟨raw,_,u,xu⟩|⟨sw,j,u,jl,xu⟩|⟨pure,j,jl,xu⟩
  · have id:G=G₀:=left (le_of_lt (rr.symm ▸ raw))
    rw [id]
    exact c30rTod5_the_unmodified_room_of_the_same_actual_positive_filling_reads_its_current_canonical_tensor_in_the_same_harmonic_inverse
      N Qe W s hs k cart forward x xe old terminal u xu ks ki
  · rw [labels] at jl
    rcases j with ⟨i,a⟩
    change i=l at jl
    subst i
    let j:Σi,J i:=⟨l,a⟩
    let m:C30RTod5SignedFillIndex H (Σi,J i):=.inr j
    let y:=C.chart m x
    let n:Ω→SpaceModel:=fun β=>(mark ((θ l a).symm β)).val
    let rad:=c30rTod5NativeSignedAffineRadius true ε g
    let f:SpaceModel→SpaceModel:=fun w=>rad (L.symm w).1 • n (L.symm w).2
    have xm:x∈(C.chart m).source:=WR.atHome (.switch j u) xu
    have yt:y∈(C.chart m).target:=(C.chart m).map_source xm
    obtain ⟨rp',_,βt,_,qty,_,absY⟩:=
      c30rTod5_each_outer_terminal_chart_reads_its_inverse_at_the_actual_log_of_its_whole_signed_physical_radius e c p θ X L A dom read j g gp pshape y yt
    rw [(C.chart m).left_inv xm] at qty
    have rlog:Real.log ‖k x.val.2.val‖=Real.log (rad (L.symm y).1):=by
      rw [←readR _ ex,qty]
    have rq:rad (L.symm y).1=‖k x.val.2.val‖:=by
      have z:=congrArg Real.exp rlog
      rw [Real.exp_log (rr ▸ rx),Real.exp_log rp'] at z
      exact z.symm
    have abs':|(L.symm y).1|=g*(3*ε-‖k x.val.2.val‖):=by
      rw [absY,pshape]
      change g*(Real.exp (c l)-Real.exp (Real.log (rad (L.symm y).1)))=_
      have rp₀:0<rad (L.symm y).1:=rp'
      rw [Real.exp_log rp₀,rq]
      change g*(Real.exp (c l)-‖k x.val.2.val‖)=g*(3*(Real.exp (c l)/3)-‖k x.val.2.val‖)
      ring
    have sw₁:ε≤‖k x.val.2.val‖:=sw.1
    have sw₂:‖k x.val.2.val‖≤2*ε:=sw.2
    have lo:g*ε≤|(L.symm y).1|:=by rw [abs'];exact mul_le_mul_of_nonneg_left (by linarith only [sw₂]) gp.le
    have hi:|(L.symm y).1|≤g*(2*ε):=by rw [abs'];exact mul_le_mul_of_nonneg_left (by linarith only [sw₁]) gp.le
    have late₀:S<rad (L.symm y).1:=by rw [rq,←rr];exact late
    obtain ⟨fD,reads,met⟩:=
      applySwitch j mark n src angs (fun _ _=>rfl) c p φ X L A R W P s hs band dom read install g gp pshape old terminal u x
        lo hi late₀ xu
        ((congrFun labels j).symm ▸ kind) ((congrFun labels j).symm ▸ time)
        ((congrFun labels j).symm ▸ gap) ((congrFun labels j).symm ▸ scale)
        ((polar a _ βt).1) ((polar a _ βt).2 _)
    have cv:∀w∈(C.chart m).target,k ((C.chart m).symm w).val.2.val=f w:=
      reads
    have eq:f y=cart x:=(cv y yt).symm.trans (by rw [(C.chart m).left_inv xm];exact (forward x xe).2.symm)
    have kCut:=c30rTod5_the_overlap_weight_read_by_the_true_filling_is_the_real_cartesian_radius_cutoff_at_each_original_switch_point
      N Qe W old terminal j u x xu (by rw [labels];exact side.symm ▸ ex)
      ε ‖cart x‖ (by rw [labels,rr];exact cutWeight)
    refine ⟨m,xm,f,fD,?_ ,?_⟩
    · let U:=(C.chart m).target∩(C.chart m).symm ⁻¹' cart.source
      have O:IsOpen U:=(C.chart m).continuousOn_symm.isOpen_inter_preimage (C.chart m).open_target cart.open_source
      have yU:y∈U:=⟨yt,by change (C.chart m).symm y∈cart.source;rw [(C.chart m).left_inv xm];exact xe⟩
      exact (O.eventually_mem yU).mono (fun w hw=>(forward _ hw.2).2.trans (cv w hw.1))
    · change Z.actualTensor s m y=
        (actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ f y))).transpose*
          c30rTod5GenuineNativeTemporalCutoff
            (restMassActualNativeSpacetimeTensorPull V (c30rGlobalSharpTensor Qe s) (restTimeWrittenSlice 0 (f y))) M
            (WR.physicalFilling.cut (.switch j u) y)*
          actualFillingStationaryBlock (actualSpatialTransferMatrix (fderiv ℝ f y)) at met
      rw [eq,kCut] at met
      exact met
  · rw [labels] at jl
    rcases j with ⟨i,a⟩
    change i=l at jl
    subst i
    let j:Σi,J i:=⟨l,a⟩
    let m:C30RTod5SignedFillIndex H (Σi,J i):=.inr j
    let y:=C.chart m x
    let n:Ω→SpaceModel:=fun β=>(mark ((θ l a).symm β)).val
    let rad:=c30rTod5NativeSignedAffineRadius true ε g
    let f:SpaceModel→SpaceModel:=fun w=>rad (L.symm w).1 • n (L.symm w).2
    have xm:x∈(C.chart m).source:=WR.atHome (.cap j) xu
    have yt:y∈(C.chart m).target:=(C.chart m).map_source xm
    obtain ⟨rp',_,βt,_,qty,_,absY⟩:=
      c30rTod5_each_outer_terminal_chart_reads_its_inverse_at_the_actual_log_of_its_whole_signed_physical_radius e c p θ X L A dom read j g gp pshape y yt
    rw [(C.chart m).left_inv xm] at qty
    have rlog:Real.log ‖k x.val.2.val‖=Real.log (rad (L.symm y).1):=by
      rw [←readR _ ex,qty]
    have rq:rad (L.symm y).1=‖k x.val.2.val‖:=by
      have z:=congrArg Real.exp rlog
      rw [Real.exp_log (rr ▸ rx),Real.exp_log rp'] at z
      exact z.symm
    have abs':|(L.symm y).1|=g*(3*ε-‖k x.val.2.val‖):=by
      rw [absY,pshape]
      change g*(Real.exp (c l)-Real.exp (Real.log (rad (L.symm y).1)))=_
      have rp₀:0<rad (L.symm y).1:=rp'
      rw [Real.exp_log rp₀,rq]
      change g*(Real.exp (c l)-‖k x.val.2.val‖)=g*(3*(Real.exp (c l)/3)-‖k x.val.2.val‖)
      ring
    have be:(L.symm y).1≠0:=by
      have ne:0<3*ε-‖k x.val.2.val‖:=by linarith [rr ▸ bound]
      exact abs_pos.mp (abs'.symm ▸ mul_pos gp ne)
    have bound₀:rad (L.symm y).1≤9*ε/4:=by rw [rq,←rr];exact bound
    obtain ⟨fD,reads,met⟩:=
      c30rTod5_the_actual_pure_outer_buffer_and_the_same_harmonic_inverse_read_the_exact_canonical_cartesian_tensor_at_every_positive_parameter
        N Qe unit k eAF B A₀ Bp reader e θ j mark n src angs (fun _ _=>rfl) c p φ X L A R W P s hs dom read install g gp pshape old terminal x
        be bound₀ xu
        ((congrFun labels j).symm ▸ kind) ((congrFun labels j).symm ▸ time)
        ((congrFun labels j).symm ▸ gap) ((congrFun labels j).symm ▸ scale)
        ((polar a _ βt).1) ((polar a _ βt).2 _)
    have cv:∀w∈(C.chart m).target,k ((C.chart m).symm w).val.2.val=f w:=
      fun w wT=>(reads w wT).1
    refine ⟨m,xm,f,fD,?_ ,?_⟩
    · let U:=(C.chart m).target∩(C.chart m).symm ⁻¹' cart.source
      have O:IsOpen U:=(C.chart m).continuousOn_symm.isOpen_inter_preimage (C.chart m).open_target cart.open_source
      have yU:y∈U:=⟨yt,by change (C.chart m).symm y∈cart.source;rw [(C.chart m).left_inv xm];exact xe⟩
      exact (O.eventually_mem yU).mono (fun w hw=>(forward _ hw.2).2.trans (cv w hw.1))
    · rw [right (le_of_lt (rr.symm ▸ pure))]
      exact met

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_all_three_actual_outer_regions_of_the_same_signed_sharp_filling_read_the_same_harmonic_cartesian_cutoff_tensor_at_each_physical_parameter
