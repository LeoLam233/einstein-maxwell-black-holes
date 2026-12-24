import C30RTod6OneGenuineRetainedPageAcrossACompactMovingAngularWindowGivesTheSameLiteralRoofAndItsPhysicalNativeMetricForEveryNormalizedFilling
import C30RTod6EveryAngleOfOneCompactOriginalFiniteEndReceptionHasItsUniformMeasuredPhysicalTiltForAllTheGenuineLateSharpFillingsOnTheVerySameNativePage
import C30RTod6TheOriginalCompactMaximalResidualAndItsRealBoundedMaterialRoofPayTheCanonicalObserverAngleOnTheActualNormalizedPositiveEndWithoutAnySeparateGeometricMaximalityOrNormal
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric ContinuousLinearMap Matrix ClassificationInput WedgeEdge TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "I₂"=>𝓘(ℝ,Ω)
local notation "PC"=>(RModel.prod I₂)
variable {M S I J:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 [ChartedSpace E M][IsManifold STModel ∞ M][TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}[Fintype I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Q"=>C30RBase H

/-- The actual predicate at one physical scale and one uncut native depth; the chart and its original P are selected before the angular centre and before the maximal solution is inspected. -/
def C30RTod6TheSameActualFillingRoofHasItsRealOpenMaterialObserverAndUncutPhysicalRegister
 (J:Type*)(N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(i:I)(θ:OpenPartialHomeomorph (Y i) Ω)(act:StationaryFlow (Y i))
 (Xw:E→M)(κ μ η B b₀ σ width A₀ m ε cut:ℝ)(centres:Set Ω):Prop:=
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 let box:={x:V| |c30rTod5FiniteComparisonLog width x|≤width ∧ |x 1|≤A₀ ∧ |x 2|≤A₀}
 ∃U:Opens V,box⊆U ∧
 ∀(b c:I→ℝ)(outer:I→Bool)(φ:I→ℝ→ℝ),
 b i=cut → (∀k,b k+1+Real.log 8<c k)→(∀k,StrictAnti (φ k))→(∀k,φ k (b k)=1)→
 ∀(X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]V)
   (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q J Ω)
   (R:C30RTod5ActualSameTruncationShellRoster A L I)(band:Set ℝ)
   (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
   (old:Bool×Q)(terminal:J)(base:c30rTod5SameOriginalCut e c),
   (∀k,R.side k=Subtype.val ⁻¹' (e k).source)→
   (∀k,let g:=(c30rTod5PhysicalDepthGap (outer k) (c k) (b k))⁻¹
       let eps:=c30rTod5OriginalRatioScale (outer k) (c k)
       R.hi k=g*(if outer k then 2*eps else 3*eps/4))→
   let K:=c30rTod5SameOriginalCut e c
   let d:=X.radius∘(Subtype.val:K→Q)
   let D:=ActualFillingDouble d
   let C:=A.closedWrittenDoubleCover.repackNative L
   letI:=C.sameChartedSpace d
   letI:=C.sameDoubleIsManifold d
   let Z:=W.actualWholePhysicalFill old terminal
   ∃P:OpenPartialHomeomorph Q D,
   (∀q,q∈P.source ↔ q∈(e i).source ∧ (e i q).1<b i) ∧
   (∀v∈P.source,∃hv:v∈K,P v=actualFillingDoubleIncl d true ⟨v,hv⟩) ∧
   ∀[T2Space D][PreconnectedSpace D]
     (A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')
     (j:D→C30RTod5SignedFillIndex H J),
     (∀x,A'.chart x=C.chart (j x))→(∀p:K,0<d p→j (actualFillingDoubleIncl d true p)=.inl (true,p.val))→
     (∀s∈band,∀x y,F.G s x y=Z.actualTensor s (j x) y)→
     ∀(s:ℝ),s∈band→s∈Icc (0:ℝ) 1→∀(ref:D)(u:D→ᵇℝ),
     C30RTod5ActualNormalizedSharpZero F ref s u→
     (∀p y,y∈(A'.chart p).target→∃L':E≃L[ℝ]E,∀v w,actualFillingPair4 (F.G s p y) v w=graphMinkowskiPair (L' v) (L' w))→
     (∀v:D,v.val.2.val∈(e i).source ∧ b₀≤(e i v.val.2.val).1→|u v|≤B)→
     ∀y∈centres,let y₀:=fun x:V=>θ.symm (y+ε • (x 1,x 2))
     let q:=fun (x:V)(t:ℝ)=>(e i).symm (-Real.log (ε*x 0),act.eval (-t) (y₀ x))
     let G:=c30rTod6OriginalPhysicalPositiveZoom Xw (c30rGlobalSharpTensor Qe s) μ η κ ε y
     let h:V→ℝ:=c30rTod6LiteralCorotatingRoofOfAnActualUnchangedPositivePage K (actualFillingDoubleIncl d true) (fun v=>u v) σ (fun z:V×ℝ=>q z.1 z.2)
     let jh:=actualGraphTiltedRepackImmersion h
     let ph:=actualGraphVerticalPhysicalSlope h
     let nh:=stationaryGraphNormalCoord G ph∘jh
     let Zb:=c30rTod5ClosedRectangularPhysicalComparisonBox B width A₀
     (∀p v,p∈P.source→v∈P.source→v∈(extChartAt CutModel p).source→let k:=extChartAt CutModel p
        P v∈(A'.chart (P p)).source ∧ A'.chart (P p) (P v)=k v ∧ ∀t:ℝ,
        (F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,k v))=
          c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,k v))) ∧
     (∀x∈U,∀t:ℝ,q x t∈P.source ∧ ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel ∞ (fun z:V×ℝ=>q z.1 z.2) (x,t)) ∧
     (∃O:Opens E,Zb⊆O ∧ ∀z∈O,IsUnit (G z).det ∧ (G z).transpose=G z ∧
       (∃A:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (A u) (A v)) ∧
       let r:=actualAxisRepack z
       (N.product (σ*r.1,q r.2 r.1)).val=Xw (c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ η κ z)) ∧
     (∀z∈Zb,G z 0 0<0 ∧ (G z)⁻¹ 0 0<0) ∧
     ContDiffOn ℝ ∞ h U ∧ (∀x∈U,|h x|≤B ∧ (∀t:ℝ,σ*t=u (P (q x t)) ↔ t=h x) ∧
         ∃hit:q x (h x)∈K,let v:=actualFillingDoubleIncl d true ⟨q x (h x),hit⟩
            σ*h x=u v ∧ (N.product (σ*h x,q x (h x))).val=(N.product (u v,q x (h x))).val) ∧
       (∀x∈box,0<stationaryGraphPressure G ph (jh x) ∧ chartB G (jh x) (nh x) (nh x)= -1 ∧ actualGraphImmersionMaximalGauge G jh nh x=0) ∧
       ∀x:V,x 0=1→x 1=0→x 2=0→-chartB G (jh x) (nh x) (graphActualTemporalObserver G (axisRead 0) (jh x))≤m

/-- Uniform comparison is on the very same nonstationary graph of every sufficiently late native compact zero. A common tilt bound, a single physical scale and the uncut window are chosen before the filling index and the solution; no normal, zero geometric trace, recalled height chart or external compactness certificate for the sequence occurs among the inputs. -/
theorem c30rTod6_all_angular_centres_in_one_true_late_finite_end_page_measure_the_same_real_root_and_own_its_native_metric_four_flight_and_timelike_material_clock
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(a:I→ℝ)
 (targets:∀i,(e i).target=Ioi (a i)×ˢ(univ:Set (Y i)))
 (disj:Pairwise (fun i j=>Disjoint (e i).source (e j).source))
 (i:I)[ChartedSpace Ω (Y i)][IsManifold I₂ ∞ (Y i)](l κ:ℝ)(kp:0<κ)
 (X₀:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))(phase:C30RTod5ActualCommonCapAngularPhase X₀)
 (travel:C30RTod5ActualOldInnerPhysicalTravel N (e i) l κ X₀ phase)
 (gap:∀q:Q,c30rOriginalF H (N.product (0,q)).val<1):
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 ContMDiffOn PC CutModel ∞ (e i).symm (e i).target →
 ∀(θ:OpenPartialHomeomorph (Y i) Ω),(ContMDiffOn I₂ I₂ ∞ θ.symm θ.target)→
 ∀(centres:Set Ω),IsCompact centres→centres⊆θ.target→
 ∀(B b₀ σ:ℝ),σ^2=1→∀(Xw:E→M)(μ η R A₀ m rad:ℝ),0<R→0<A₀→1≤m→0<rad→
 (∀y∈centres,∀ε∈Ioc (0:ℝ) rad,
   let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A₀
   (∃Wg:Opens E,Z⊆Wg ∧ ∀s∈Icc (0:ℝ) 1,let G:=c30rTod6OriginalPhysicalPositiveZoom Xw (c30rGlobalSharpTensor Qe s) μ η κ ε y
     (∀j k,ContDiffOn ℝ ∞ (fun z=>G z j k) Wg) ∧ ∀z∈Wg,IsUnit (G z).det ∧ (G z).transpose=G z ∧ ∃L:E≃L[ℝ]E,∀v w,chartB G z v w=graphMinkowskiPair (L v) (L w)) ∧
   ∀s∈Icc (0:ℝ) 1,let G:=c30rTod6OriginalPhysicalPositiveZoom Xw (c30rGlobalSharpTensor Qe s) μ η κ ε y
     (∀z∈Z,G z 0 0<0 ∧ (G z)⁻¹ 0 0<0) ∧ c30rTod6AHeightControlledFutureMaximalGraphHasBoundedPhysicalTimeAngle G B R A₀ m)→
 let act:=c30rTod6NativeFiniteClockPhase phase.action phase.ang σ
 (∀Z:Set E,IsCompact Z→(∀z∈Z,0<axisRead 1 z)→∃e₀>0,∃Ym:Opens Ω,∃Wm:Opens E,centres⊆Ym ∧ Z⊆Wm ∧ ∀y∈Ym,
  ∀ε∈Ioc (0:ℝ) e₀,∀z∈Wm,let t:=axisRead 0 z;let r:=c30rTod5FiniteZoomMaterialRadius ε z;let m:=c30rTod5FiniteZoomMaterialAngle y ε z
  let f:=c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ η κ z
  (N.product (σ*t,(e i).symm (-Real.log r,act.eval (-t) (θ.symm m)))).val=Xw f ∧
    ∀s:ℝ,IsUnit (c30rTod6OriginalPhysicalPositiveZoom Xw (c30rGlobalSharpTensor Qe s) μ η κ ε y z).det→MDifferentiableAt STModel STModel Xw f)→
 ∀(cuts:ℕ→ℝ),Tendsto cuts atTop atTop→∃ε₀>0,
 ∀ε∈Ioc (0:ℝ) ε₀,∃N₀:ℕ,∀n≥N₀,
 C30RTod6TheSameActualFillingRoofHasItsRealOpenMaterialObserverAndUncutPhysicalRegister J N Qe e i θ act Xw κ μ η B b₀ σ R A₀ m ε (cuts n) centres:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro es θ inv centres dc dy B b₀ σ ss Xw μ η R A₀ m rad rp ap mp dp localBook act material cuts grows
 let box:={x:V| |c30rTod5FiniteComparisonLog R x|≤R ∧ |x 1|≤A₀ ∧ |x 2|≤A₀}
 let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A₀
 have zc:IsCompact Z:=c30rTod5_the_actual_four_dimensional_comparison_box_is_compact_in_the_true_linear_physical_slots B R A₀
 have posZ(z:E)(hz:z∈Z):0<axisRead 1 z:=(Real.exp_pos _).trans_le hz.2.1.1
 obtain ⟨v₀,vp,Ym,V₀,cover,zv,events⟩:=material Z zc posZ
 obtain ⟨proj,boxCompact,_,_,inbox,_,coords,_⟩:=c30rTod5_the_same_smooth_local_maximal_graph_needs_no_height_and_angle_extension_inside_its_actual_positive_ray_box R A₀ rp ap
 have base:box.Nonempty:=⟨proj 0,inbox 0⟩
 have pos(x:V)(hx:x∈box):0<x 0:=(Real.exp_pos _).trans_le ((coords x).mp hx).1.1
 obtain ⟨u₀,up,after⟩:=c30rTod6_the_same_original_positive_page_carries_every_true_moving_angular_observation_in_its_own_literal_filling_root_and_its_exact_native_metric N Qe e a targets disj i l κ kp X₀ phase travel gap es θ inv centres dc dy box boxCompact base pos b₀ cuts grows
 refine ⟨min rad (min v₀ u₀),lt_min dp (lt_min vp up),?_⟩
 intro ε he
 have re:ε∈Ioc (0:ℝ) rad:=⟨he.1,he.2.trans (min_le_left _ _)⟩
 have ve:ε∈Ioc (0:ℝ) v₀:=⟨he.1,he.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
 have ue:ε∈Ioc (0:ℝ) u₀:=⟨he.1,he.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
 obtain ⟨n₀,ns⟩:=after ε ue;refine ⟨n₀,?_⟩
 intro n hn;obtain ⟨U,boxU,fills⟩:=ns n hn;refine ⟨U,boxU,?_⟩
 intro b c outer φ cutEq late anti one X L A roster band W old terminal basept side scale K d D C Zfill
 letI:ChartedSpace V D:=C.sameChartedSpace d
 letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
 obtain ⟨P,src,inc,keep⟩:=fills b c outer φ cutEq late anti one X L A roster band W old terminal basept side scale
 refine ⟨P,src,inc,?_⟩
 intro _ _ A' F idx charts tags fields s sb hs ref u sol Lor bounded y hy y₀ q G h jh ph nh Zb
 obtain ⟨⟨Wg,zg,wgAll⟩,cost⟩:=localBook y hy ε re
 obtain ⟨reg,joint,good,reads⟩:=keep A' F idx charts tags fields s σ sb hs ss ref u sol Lor B bounded y hy
 have smooth(p:D):ContDiffOn ℝ ∞ (u∘(A'.chart p).symm) (A'.chart p).target:=by
   have pk:(A'.chart p)∈IsManifold.maximalAtlas CutModel ∞ D:=by
     rw [charts p];exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨idx p,rfl⟩
   exact contMDiffOn_iff_contDiffOn.mp (sol.1.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas pk))
 have native(p:ActualFillingDouble d)(y:V)(hy:y∈(A'.chart p).target):∃L:E≃L[ℝ]E,∀v w,chartB ((F.nativeSharp s).metricAt 0 p) (actualAxisRepack.symm (0,y)) v w=graphMinkowskiPair (L v) (L w):=by
   obtain ⟨L,g⟩:=Lor p y hy;refine ⟨L,?_⟩;intro v w
   let G:=(F.nativeSharp s).metricAt 0 p
   let z:=actualFillingNativeADMRead p y
   have swap:actualFillingPair4 (G z) w v=chartB G z v w:=by
     rw [actualFillingPair4,chartB_eval];apply Finset.sum_congr rfl;intro i _
     rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro k _;ring
   change chartB G z v w=_
   rw [←swap]
   change actualFillingPair4 ((F.nativeSharp s).metricAt 0 p (actualFillingNativeADMRead p y)) w v=_
   rw [F.nativeSharpReadsAllOriginalMetricSlots,g]
   simp only [graphMinkowskiPair,mul_comm]
 let π:E→V:=fun z=>(actualAxisRepack z).2
 let tt:E→ℝ:=fun z=>(actualAxisRepack z).1
 let ttq:E→Q:=fun z=>q (π z) (tt z)
 let tm:E→ℝ:=fun z=>σ*tt z
 have ps:ContDiff ℝ ∞ π:=contDiff_snd.comp actualAxisRepack.contDiff
 have ts:ContDiff ℝ ∞ tt:=contDiff_fst.comp actualAxisRepack.contDiff
 let W':Opens E:=⟨(Wg:Set E)∩((V₀:Set E)∩π ⁻¹' (U:Set V)),Wg.isOpen.inter (V₀.isOpen.inter (U.isOpen.preimage ps.continuous))⟩
 have zIn:Z⊆W':=by
   intro z hz;refine ⟨zg hz,zv hz,boxU ((coords _).mpr ?_)⟩
   change axisRead 1 z∈Icc (Real.exp (-R)) (Real.exp R) ∧ axisRead 2 z∈Icc (-A₀) A₀ ∧ axisRead 3 z∈Icc (-A₀) A₀
   exact hz.2
 obtain ⟨slot,point⟩:=wgAll s hs
 have iso(z:E)(hz:z∈W'):MDifferentiableAt STModel STModel Xw (c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ η κ z) ∧
   (N.product (tm z,ttq z)).val=Xw (c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ η κ z):=by
   have ev:=events y (cover hy) ε ve z hz.2.1
   exact ⟨ev.2 s (point z hz.1).1,ev.1⟩
 have stay(z:E)(hz:z∈W'):ttq z∈P.source ∧ ContDiffAt ℝ ∞ tm z ∧ ContMDiffAt STModel CutModel ∞ ttq z:=by
   have w:=joint (π z) hz.2.2 (tt z)
   have qa:ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel ∞ (fun p:V×ℝ=>q p.1 p.2) (π z,tt z):=w.2
   have pa:ContMDiffAt STModel 𝓘(ℝ,V×ℝ) ∞ (fun a:E=>(π a,tt a)) z:=contMDiffAt_iff_contDiffAt.mpr (ps.prodMk ts).contDiffAt
   exact ⟨w.1,(contDiff_const.mul ts).contDiffAt,ContMDiffAt.comp (I:=STModel) (I':=𝓘(ℝ,V×ℝ)) (I'':=CutModel) (f:=fun a:E=>(π a,tt a)) (g:=fun p:V×ℝ=>q p.1 p.2) z qa pa⟩
 have lifted(x:V)(hx:x∈U):tm (jh x)=u (P (ttq (jh x))):=by
   have eq:(actualAxisRepack (jh x))=(h x,x):=actualAxisRepack.apply_symm_apply _
   change σ*(actualAxisRepack (jh x)).1=u (P (q (actualAxisRepack (jh x)).2 (actualAxisRepack (jh x)).1))
   rw [eq];exact ((reads x hx).2.1 (h x)).mpr rfl
 have ds : ∀z∈Z,G z 0 0<0:=fun z hz=>((cost s hs).1 z hz).1
 refine ⟨reg,joint,⟨W',zIn,fun z hz=>⟨(point z hz.1).1,(point z hz.1).2.1,(point z hz.1).2.2,(iso z hz).2⟩⟩,(cost s hs).1,good,?_,?_⟩
 · intro x hx
   obtain ⟨price,fibre,_,event⟩:=reads x hx
   exact ⟨price,fibre,event⟩

 exact c30rTod6_a_solved_true_compact_filling_whose_own_actual_corotating_roof_fits_the_original_physical_rindler_rectangle_already_pays_its_measured_central_future_angle_without_an_independent_observer_or_maximal_equation
    N Qe A' (F.nativeSharp s) P s 0 u smooth sol.2.2.1 sol.2.2.2 native Xw μ η κ ε he.1 y W' tm ttq U h good B R A₀ m rp ap
    iso reg stay (fun j k=>(slot j k).mono (fun _ hz=>hz.1)) (fun z hz=>point z hz.1)
    lifted boxU (fun x hx=>(reads x (boxU hx)).1) zIn ds (cost s hs).2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_all_angular_centres_in_one_true_late_finite_end_page_measure_the_same_real_root_and_own_its_native_metric_four_flight_and_timelike_material_clock
