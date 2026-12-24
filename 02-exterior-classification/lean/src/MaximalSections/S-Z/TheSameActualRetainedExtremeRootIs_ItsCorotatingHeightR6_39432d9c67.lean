import C30RTod5TheAlreadySelectedExtremeAngularReaderPaysItsActualFixedAlphaLorentzAndCompleteMetricBudgetForAllCanonicalParametersBeforeAnyCompactFilling
import C30RTod6EveryGenuineCompactStationaryADMFillingProducesItsOwnUncutGeometricMaximalNormalBeforeAnyTimeMixingPhysicalReread

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BoundedContinuousFunction BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S D:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace D][T2Space D][ChartedSpace V D][IsManifold CutModel ∞ D]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

set_option maxHeartbeats 0 in
/-- The original product graph of the actual native compact zero is already
spacelike on its own unchanged positive page. This step precedes and does
not require the existence of its fixed-alpha recut. -/
theorem c30rTod5_the_same_native_filled_root_pays_its_actual_retained_original_sharp_spacelike_tangent_and_smooth_height_before_corotation
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (A:ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A)
    (P:OpenPartialHomeomorph (C30RBase H) D)(s:ℝ)(base:D)(u:D→ᵇℝ)
    (solved:C30RTod5ActualNormalizedSharpZero F base s u)
    (inv:∀p,ContMDiffOn 𝓘(ℝ,V) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (lor:∀p y,y∈(A.chart p).target→∃L:E≃L[ℝ]E,∀v w,
      chartB ((F.nativeSharp s).metricAt 0 p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w)):
    letI:=H.actualOrbitChartedSpace
    let U:=fun p:C30RBase H=>(N.product (u (P p),p)).val
    (∀p y,p∈P.source→y∈P.source→y∈(extChartAt CutModel p).source→
      let a:=extChartAt CutModel p
      P y∈(A.chart (P p)).source ∧ A.chart (P p) (P y)=a y ∧ ∀t:ℝ,
        (F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,a y))=
          c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,a y)))→
    ContMDiffOn CutModel RModel ∞ (fun p=>u (P p)) P.source ∧
    ∀p∈P.source,∀w:TangentSpace CutModel p,
      let v:=mfderiv CutModel STModel U p w
      0≤c30rGlobalSharpTensor Qe s (U p) v v:=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro U reg
  have uc(p:D):ContDiffOn ℝ ∞ (u∘(A.chart p).symm) (A.chart p).target:=
    contMDiffOn_iff_contDiffOn.mp (solved.1.comp_contMDiffOn (inv p))
  have localRead(p:C30RBase H)(pp:p∈P.source):
      let a:=extChartAt CutModel p
      let b:=P p
      let h:=u∘(A.chart b).symm
      (fun q=>u (P q))=ᶠ[𝓝 p](h∘a):=by
    intro a b h
    have xp:p∈a.source:=mem_extChartAt_source p
    filter_upwards [P.open_source.eventually_mem pp,(isOpen_extChartAt_source p).eventually_mem xp] with q qP qa
    obtain ⟨member,r,_⟩:=reg p q pp qP qa
    change u (P q)=u ((A.chart b).symm (a q))
    rw [←r,(A.chart b).left_inv member]
  have loc(p:C30RBase H)(pp:p∈P.source):ContMDiffAt CutModel RModel ∞ (fun p=>u (P p)) p:=by
    let a:=extChartAt CutModel p
    let b:=P p
    let h:=u∘(A.chart b).symm
    have xp:p∈a.source:=mem_extChartAt_source p
    have yy:a p∈(A.chart b).target:=by
      rw [←(reg p p pp pp xp).2.1]
      exact (A.chart b).map_source (A.memSource b)
    have hs:ContDiffAt ℝ ∞ h (a p):=(uc b).contDiffAt ((A.chart b).open_target.mem_nhds yy)
    have as:ContMDiffAt CutModel CutModel ∞ a p:=contMDiffAt_extChartAt' (by simpa only [a,extChartAt_source] using xp)
    exact ((contMDiffAt_iff_contDiffAt.mpr hs).comp p as).congr_of_eventuallyEq (localRead p pp)
  refine ⟨fun p pp=>(loc p pp).contMDiffWithinAt,?_⟩
  intro p pp w v
  let a:=extChartAt CutModel p
  let b:=P p
  let f:=F.nativeSharp s
  let G:=f.metricAt 0 b
  let h:=u∘(A.chart b).symm
  let y:=a p
  let k:=actualGraphTiltedRepackImmersion h
  let z:=k y
  let X:=c30rSourceRoom N p
  let O:Opens V:=⟨(A.chart b).target,(A.chart b).open_target⟩
  have xp:p∈a.source:=mem_extChartAt_source p
  have r:=reg p p pp pp xp
  have yy:y∈O:=by change a p∈(A.chart b).target;rw [←r.2.1];exact (A.chart b).map_source (A.memSource b)
  have geo:=c30rTod6_each_actual_compact_ADM_zero_already_pays_its_own_smooth_future_normal_induced_Gram_and_geometric_zero_trace_everywhere_in_the_uncut_original_stationary_room
    A f 0 b u uc solved.2.2.1 solved.2.2.2 O (fun _ t=>t) G h (fun _ _=>rfl) (fun _ _ _=>rfl) (lor b)
  let n:=stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope h) z
  have unitN:chartB G z n n= -1:=(geo.2.2 y yy).2.2.1
  have orth(w:V):chartB G z n (fderiv ℝ k y w)=0:=(geo.2.2 y yy).2.2.2.2.1 w
  have ys:y∈a.target:=a.map_source xp
  have Z:c30rInsideSource H p z:=by
    change (actualAxisRepack (actualAxisRepack.symm (h y,y))).2∈a.target
    simpa only [actualAxisRepack.apply_symm_apply] using ys
  have raw:G z=restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s) z:=by
    ext i j
    change G z i j=c30rGlobalSharpTensor Qe s (X z) (mfderiv NativeSpaceTimeModel STModel X z (eAxis i))
      (mfderiv NativeSpaceTimeModel STModel X z (eAxis j))
    exact (congrArg (fun B:Matrix Ix4 Ix4 ℝ=>B i j) (r.2.2 (h y))).trans
      (c30rEveryChartReadsSameSharpGlobalTensor N Qe p s z Z i j)
  have eq:U=ᶠ[𝓝 p]X∘(k∘a):=by
    filter_upwards [localRead p pp,(isOpen_extChartAt_source p).eventually_mem xp] with q hq qa
    change (N.product (u (P q),q)).val=(N.product (h (a q),a.symm (a q))).val
    rw [a.left_inv qa]
    exact congrArg (fun t:ℝ=>(N.product (t,q)).val) (show u (P q)=h (a q) from hq)
  have aS:ContMDiffAt CutModel CutModel ∞ a p:=
    contMDiffAt_extChartAt' (by simpa only [a,extChartAt_source] using xp)
  have as:MDifferentiableAt CutModel CutModel a p:=aS.mdifferentiableAt (by simp)
  have hs:DifferentiableAt ℝ h y:=
    ((uc b).contDiffAt (O.isOpen.mem_nhds yy)).differentiableAt (by simp)
  have jsm:ContDiffAt ℝ ∞ (actualAxisRepack.symm:ℝ×V→E) (h y,y):=
    actualAxisRepack.symm.contDiff.contDiffAt
  have kd:DifferentiableAt ℝ k y:=by
    let J:V→ℝ×V:=fun q=>(h q,q)
    have hj:DifferentiableAt ℝ J y:=hs.prodMk differentiableAt_id
    have hd:DifferentiableAt ℝ (actualAxisRepack.symm:ℝ×V→E) (J y):=jsm.differentiableAt (by simp)
    change DifferentiableAt ℝ ((actualAxisRepack.symm:ℝ×V→E)∘J) y
    exact hd.comp y hj
  have xd:MDifferentiableAt NativeSpaceTimeModel STModel X z:=(c30rSourceRoomSmooth N p z Z).mdifferentiableAt (by simp)
  let W₀:=fderiv ℝ k y (mfderiv CutModel CutModel a p w)
  have d0:(mfderiv CutModel STModel U p:V→L[ℝ]E)=
      (mfderiv CutModel STModel (X∘(k∘a)) p:V→L[ℝ]E):=by
    refine ContinuousLinearMap.ext ?_
    intro v
    have e:=congrArg (fun d:V→L[ℝ]E=>d v) (eq.mfderiv_eq (I:=CutModel) (I':=STModel))
    first
    | exact e
    | simpa [tangentSpaceCast,ContinuousLinearMap.comp_apply] using e
  have kd0:MDifferentiableAt CutModel NativeSpaceTimeModel k (a p):=kd.mdifferentiableAt
  have kd1:MDifferentiableAt CutModel NativeSpaceTimeModel (k∘a) p:=kd0.comp p as
  have xd1:MDifferentiableAt NativeSpaceTimeModel STModel X ((k∘a) p):=xd
  have readK:(mfderiv CutModel NativeSpaceTimeModel (k∘a) p) w=W₀:=by
    rw [mfderiv_comp_apply p kd0 as w,mfderiv_eq_fderiv] <;> rfl
  have d:v=mfderiv NativeSpaceTimeModel STModel X z W₀:=by
    calc
      v=(mfderiv CutModel STModel (X∘(k∘a)) p) w:=
        congrArg (fun d:V→L[ℝ]E=>d w) d0
      _=(mfderiv NativeSpaceTimeModel STModel X z) ((mfderiv CutModel NativeSpaceTimeModel (k∘a) p) w):=
        mfderiv_comp_apply p xd1 kd1 w
      _=_:=congrArg (fun v:E=>mfderiv NativeSpaceTimeModel STModel X z v) readK
  have gh:0≤chartB G z W₀ W₀:=by
    obtain ⟨L,l⟩:=lor b y yy
    have hread:G z=G (actualAxisRepack.symm (0,y)):=by
      simp only [G,z,k,actualGraphTiltedRepackImmersion,ActualFillingNativeADMAtlas.metricAt,ContinuousLinearEquiv.apply_symm_apply]
    have lz(a b:E):chartB G z a b=graphMinkowskiPair (L a) (L b):=by
      simp only [chartB_eval,hread];exact l a b
    have nn:graphMinkowskiPair (L n) (L n)=-1:=(lz n n).symm.trans unitN
    have nz:L n≠0:=by
      intro h
      rw [h] at nn
      simpa [graphMinkowskiPair] using nn
    have oo:graphMinkowskiPair (L n) (L W₀)=0:=(lz n W₀).symm.trans (orth _)
    rw [lz]
    exact c30rLead14_minkowski_causal_perp_written (L n) (L W₀) nz (nn.trans_le (by norm_num)) oo
  have same:U p=X z:=eq.self_of_nhds
  have vd:0≤chartB G z W₀ W₀:=gh
  change 0≤c30rGlobalSharpTensor Qe s (U p) v v
  have tgt:=congrArg (fun a:E=>c30rGlobalSharpTensor Qe s (X z) a a) d
  have tgt₀:=congrArg (fun m:M=>c30rGlobalSharpTensor Qe s m v v) same
  have read:=c30rTod5_the_native_four_tensor_of_the_actual_physical_writer_pairs_every_original_tangent
    X (c30rGlobalSharpTensor Qe s) z W₀ W₀
  have m:chartB G z W₀ W₀=chartB (restMassActualNativeSpacetimeTensorPull X (c30rGlobalSharpTensor Qe s)) z W₀ W₀:=by
    simp only [chartB_eval,raw]
  exact (tgt₀.trans (tgt.trans ((m.trans read).symm))).symm ▸ vd

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_native_filled_root_pays_its_actual_retained_original_sharp_spacelike_tangent_and_smooth_height_before_corotation
