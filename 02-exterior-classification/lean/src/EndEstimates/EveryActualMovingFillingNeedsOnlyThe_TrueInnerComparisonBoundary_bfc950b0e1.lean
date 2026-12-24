import C30RTod6AllFourActualInnerEndsGiveTheStationaryTimeOfTheirGenuineOriginalSharpOrbitOneUniformDeepPressureInEveryReceivingChartEvenAtParameterZero
import C30RTod6TheTwoGenuineClocksNeedBeTemporalOnlyOnTheActuallyMeasuredInnerRimGraphsOfAllMovingSharpFillingsDownToParameterZero
import C30RTod6ThePressureOfOnePhysicalReferenceClockIsIndependentOfTheReceivingStationaryTileOfEachActualRetainedRootAtAnyOfItsGenuineTimes
import C30RTod6TheActualContactRootsOnDifferentCofinalDoublesChooseOnePhysicalComparisonClockBeforeEveryMovingInteriorAngleAndPayItsTrueCompactReservesDownToZero
import C30RTod5TheTrueWrittenAffineClockMeasuresItsExactInverseTimeEntryAndEveryActualComparisonMargin
namespace EMClassification.Tod4
open Set Filter Function Matrix C30RSeatEnds
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local instance : ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace
local instance : IsManifold CutModel ∞ (C30RBase H):=H.actualOrbitIsManifold

private def actualInnerNativeChart6 (p:C30RBase H):OpenPartialHomeomorph (C30RBase H) SpaceModel where
  toPartialEquiv := extChartAt CutModel p
  open_source := isOpen_extChartAt_source p
  open_target := isOpen_extChartAt_target p
  continuousOn_toFun := continuousOn_extChartAt (I:=CutModel) p
  continuousOn_invFun := continuousOn_extChartAt_symm (I:=CutModel) p

/-- The manifold, atlas, and normalized solution can change with every
cut. Across the actual parameter sequence there is just one physical
compact marked surface K, and one previously selected reference root j.
A registered zero-reference angle per real mark suffices for every theta
boundary angle needed by the maximal-section comparison. No common cap,
second normal, exterior extension, sign of the observer pairing, or
joint pressure away from the measured parameters/heights is required. -/
theorem c30rTod6_the_actual_time_observer_on_each_whole_compact_physical_inner_cut_controls_the_moving_graphs_against_the_one_chosen_late_reference_across_different_filling_manifolds
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
 (raw:∀x∈H.outside,c30rOriginalF H x<1)(K O:Set (C30RBase H))(kc:IsCompact K)(oo:IsOpen O)(ko:K⊆O)
 (B:ℕ→Type*)[∀n,TopologicalSpace (B n)][∀n,T2Space (B n)][∀n,CompactSpace (B n)]
 [∀n,ChartedSpace SpaceModel (B n)][∀n,IsManifold CutModel ∞ (B n)]
 (A:∀n,ActualSpatialMetricAtlas (B n))(F:∀n,C30RTod5ActualSameFillingSharpFamily (A n))
 (P:∀n,OpenPartialHomeomorph (C30RBase H) (B n))(op:∀n,O⊆(P n).source)
 (pi:∀n,ContMDiffOn CutModel CutModel ∞ (P n).symm (P n).target)
 (ac:∀n k,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ ((A n).chart k).symm ((A n).chart k).target)
 (s:ℕ→ℝ)(sp:∀n,s n∈Icc (0:ℝ) 1)(u:∀n,B n→ℝ)
 (us:∀n k,ContDiffOn ℝ ∞ (u n∘((A n).chart k).symm) ((A n).chart k).target)
 (uc:∀n k,ContDiffOn ℝ 2 (u n∘((A n).chart k).symm) ((A n).chart k).target)
 (pos:∀n,((F n).nativeSharp (s n)).pressureAdmissible 0 (u n))
 (h:ℝ)(heights:∀n q,q∈K→|u n (P n q)|≤h)(j:ℕ)(c:ℝ)
 (ws:ContMDiffOn CutModel RModel ∞ (fun q=>u j (P j q)) O)
 (read:∀n p,p∈K→∀q∈O,q∈(extChartAt CutModel p).source→
   P n q∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n q)=(extChartAt CutModel p) q ∧
   ∀t:ℝ,(F n).G (s n) (P n p) ((extChartAt CutModel p) q)=
     c30rGSharpFromOriginal N Q p (s n) (actualAxisRepack.symm (t,(extChartAt CutModel p) q)))
 (a l m:ℝ)(ap:0<a)(lp:0<l)(mp:0≤m)
 (aff:∀p∈K,∀q∈K,q∈(extChartAt CutModel p).source→∀r∈Icc (0:ℝ) 1,
     a≤graphActualClockSquare (c30rGSharpFromOriginal N Q p r) (axisRead 0) (c30rTod5OriginalLiftAt H p q 0))
 (floor:∀ᶠn in atTop,∀q∈K,∃(E:OpenPartialHomeomorph (C30RBase H) SpaceModel)(k:B n)(g:Cov2)(t:ℝ),
    q∈E.source ∧ C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (P n) O E k g ∧
    l≤graphActualClockSquare g (c30rTod5TrueComparisonClock ((fun x=>u j (P j x))∘E.symm) c) (actualAxisRepack.symm (t,E q)))
 (measured:∀ᶠn in atTop,∀q∈K,
   |(((F n).nativeSharp (s n)).registerSameHeight 0 (u n) (uc n) (pos n)).writtenFixedComparisonAngle
     (fun _=>0) (P n q) ((A n).chart (P n q) (P n q))|≤m):
 ∃L≥1,∀ᶠn in atTop,∀q∈K,∃(E:OpenPartialHomeomorph (C30RBase H) SpaceModel)(k:B n)(G:Cov2),
   q∈E.source ∧ C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (P n) O E k G ∧
   c30rTod6MovingOriginalGraphAndFixedClockAngle E G (fun x=>u n (P n x)) (fun x=>u j (P j x)) q c≤L:=by
  classical
  obtain ⟨I,E,EC,ET,EK,cover,tubes⟩:=c30rTod2_one_original_compact_core_produces_its_finite_true_chart_tubes_in_its_fixed_open_buffer
    (H:=H) K O kc oo ko (-h) h
  let p(i:I):C30RBase H:=i.val.val
  let e(i:I):=actualInnerNativeChart6 (p i)
  let V(i:I):Set SpaceModel:=(e i).target∩(e i).symm ⁻¹' O
  let Z(i:I):Set SpaceTimeModel:=actualAxisRepack.symm '' (Icc (-h) h ×ˢ E i)
  let w(n:ℕ)(i:I)(v:SpaceModel):=u n (P n ((e i).symm v))
  let G(i:I)(r:ℝ):=c30rGSharpFromOriginal N Q (p i) r
  have Vo(i:I):IsOpen (V i):=(e i).continuousOn_symm.isOpen_inter_preimage (e i).open_target oo
  have meet(n:ℕ)(i:I)(y:SpaceModel)(hy:y∈V i):
      let x:=(e i).symm y
      P n x∈((A n).chart (P n (p i))).source ∧ (A n).chart (P n (p i)) (P n x)=y ∧
      ∀t:ℝ,(F n).G (s n) (P n (p i)) y=G i (s n) (actualAxisRepack.symm (t,y)):=by
    intro x
    have v:=read n (p i) i.val.property x hy.2 ((e i).map_target hy.1)
    change P n x∈((A n).chart (P n (p i))).source ∧ (A n).chart (P n (p i)) (P n x)=(e i) x ∧
      ∀t:ℝ,(F n).G (s n) (P n (p i)) ((e i) x)=G i (s n) (actualAxisRepack.symm (t,(e i) x)) at v
    have xx:e i x=y:=(e i).right_inv hy.1
    rwa [xx] at v
  have maps(n:ℕ)(i:I)(y:SpaceModel)(hy:y∈V i):y∈((A n).chart (P n (p i))).target:=
    by
      let J := (A n).chart (P n (p i))
      let q := (e i).symm y
      have eq : J (P n q) = y := (meet n i y hy).2.1
      change y ∈ J.target
      rw [← eq]
      exact J.map_source (meet n i y hy).1
  have back(n:ℕ)(i:I)(y:SpaceModel)(hy:y∈V i):((A n).chart (P n (p i))).symm y=P n ((e i).symm y):=
    (congrArg ((A n).chart (P n (p i))).symm (meet n i y hy).2.1.symm).trans (((A n).chart (P n (p i))).left_inv (meet n i y hy).1)
  have sameH(n:ℕ)(i:I):EqOn (w n i) (u n∘((A n).chart (P n (p i))).symm) (V i):=by
    intro y hy
    exact congrArg (u n) (back n i y hy).symm
  have ref(i:I):ContDiffOn ℝ ∞ (w j i) (V i):=
    ((us j (P j (p i))).mono (fun _ hy=>maps j i _ hy)).congr (sameH j i)
  have loc(i:I)(z:SpaceTimeModel)(hz:z∈Z i):(actualAxisRepack z).2∈V i:=by
    obtain ⟨⟨t,y⟩,⟨_,yE⟩,rfl⟩:=hz
    change (actualAxisRepack (actualAxisRepack.symm (t,y))).2∈V i
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨ET i yE,ko (EK i y yE)⟩
  let K'(i:I):Set (ℝ×SpaceTimeModel):=Icc (0:ℝ) 1 ×ˢ Z i
  have estimates(i:I):∃D≥0,∀z∈K' i,
      a≤graphActualClockSquare (G i z.1) (axisRead 0) z.2→
      l≤graphActualClockSquare (G i z.1) (c30rTod5TrueComparisonClock (w j i) c) z.2→
      ∀n:SpaceTimeModel,chartB (G i z.1) z.2 n n= -1→
      |chartB (G i z.1) z.2 n (graphActualTemporalObserver (G i z.1) (axisRead 0) z.2)|≤m→
      |chartB (G i z.1) z.2 n (graphActualTemporalObserver (G i z.1) (c30rTod5TrueComparisonClock (w j i) c) z.2)|≤D:=by
    apply c30rTod6_the_actual_compact_inner_rim_only_uses_positive_time_pressures_at_its_chosen_points_to_transport_the_affine_angle_to_the_same_original_reference_through_zero
      N Q (p i) (w j i) (V i) (Vo i) (ref i) c (K' i) (isCompact_Icc.prod (tubes i).1)
      (fun z hz=>((tubes i).2 z.2 hz.2).1) (fun _ hz=>hz.1) _ (fun z hz=>loc i z.2 hz.2) a l m ap lp mp
    intro z _
    apply raw
    unfold c30rSourceRoom
    exact (N.product _).property
  choose D Dp useD using estimates
  let L:=max 1 (∑i:I,D i)
  refine ⟨L,le_max_left _ _,?_⟩
  filter_upwards [floor,measured] with n markedFloor angle
  obtain ⟨b,bc,near⟩:=c30rTod2_the_same_fixed_physical_height_pads_smoothly_on_each_actual_retained_positive_page
    (P n) (pi n) K O kc oo ko (op n) (fun x=>u j (P j x)) ws
  have paid(p':B n):ContDiffOn ℝ 2 (b∘((A n).chart p').symm) ((A n).chart p').target:=
    (contMDiffOn_iff_contDiffOn.mp (bc.comp_contMDiffOn (ac n p'))).of_le (by simp)
  intro q qK
  obtain ⟨i,qE,yE⟩:=cover q qK
  let y:=e i q
  let t:=u n (P n q)
  let z:=actualAxisRepack.symm (t,y)
  let k:=P n (p i)
  let g:=G i (s n)
  let shape:=actualGraphVerticalPhysicalSlope (w n i)
  let normal:=stationaryGraphNormalCoord g shape z
  have yV:y∈V i:=⟨(e i).map_source qE,by
    change (e i).symm ((e i) q)∈O
    rw [(e i).left_inv qE];exact ko qK⟩
  have zK:(s n,z)∈K' i:=⟨sp n,(t,y),⟨abs_le.mp (heights n q qK),yE⟩,rfl⟩
  have tile:C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (P n) O (e i) k g:=by
    intro x xO xe
    obtain ⟨xs,rr,rd⟩:=read n (p i) i.val.property x xO xe
    refine ⟨xs,rr,?_⟩
    intro u'
    let y':=e i x
    have eq:((F n).nativeSharp (s n)).metricAt 0 k (actualAxisRepack.symm (u',y'))=
         ((F n).nativeSharp (s n)).metricAt 0 k (actualFillingNativeADMRead k y'):=by
      simp only [ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    exact eq.trans (((F n).nativeSharpReadsAllOriginalMetricSlots (s n) 0 k y').trans (rd _))
  have ktime:g z=g (c30rTod5OriginalLiftAt H (p i) q 0):=((meet n i y yV).2.2 t).symm.trans ((meet n i y yV).2.2 0)
  have affine:a≤graphActualClockSquare g (axisRead 0) z:=by
    have old:=aff (p i) i.val.property q qK qE (s n) (sp n)
    rw [c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric] at old ⊢
    rwa [ktime]
  obtain ⟨E',k',g',t',qE',tile',qfloor⟩:=markedFloor q qK
  have p1:=c30rTod6_the_same_original_reference_clock_has_exactly_its_centered_native_pressure_in_every_true_receiving_chart_at_all_actual_times
     (A n) (F n) (s n) (P n) E' O oo (op n) q (ko qK) qE' k' g' (fun x=>u j (P j x)) b paid (near q qK) tile' t' c
  have p2:=c30rTod6_the_same_original_reference_clock_has_exactly_its_centered_native_pressure_in_every_true_receiving_chart_at_all_actual_times
     (A n) (F n) (s n) (P n) (e i) O oo (op n) q (ko qK) qE k g (fun x=>u j (P j x)) b paid (near q qK) tile t c
  have theta:l≤graphActualClockSquare g (c30rTod5TrueComparisonClock (w j i) c) z:=(qfloor.trans_eq p1).trans_eq p2.symm
  have trueH:(w n i)=ᶠ[𝓝 y] u n∘((A n).chart k).symm:=
    (Vo i).eventually_mem yV |>.mono (fun v hv=>sameH n i hv)
  have sd:actualGraphVerticalPhysicalSlope (w n i)=c30rHeightSlope (w n i):=by
    funext z' b';exact actualGraph_same_regraph_actual_slope_in_Appendix_axis (w n i) (actualAxisRepack z').2 b'
  let Ln:=fun r b'=>c30rTod2OriginalStationaryComparisonL N Q r ((P n).symm b')
  have scale:Ln (s n) (((A n).chart k).symm y)=c30rSourceL N Q (p i) (s n) z:=by
    dsimp only [Ln]
    rw [back n i y yV,(P n).left_inv (op n yV.2)]
    exact c30rTod2_the_literal_original_L_on_the_quotient_reads_the_identical_scalar_at_every_true_stationary_time N Q (p i) (s n) t y yV.1
  have root:=c30rTod6_an_existing_moving_filling_root_pays_exactly_the_original_contact_inequality_and_true_pressure_everywhere_in_a_retained_tile_at_its_own_or_any_time
    N Q (A n) (F n) Ln (s n) (u n) (uc n) (pos n) (p i) k y (maps n i y yV) (w n i) trueH t ((meet n i y yV).2.2 t) scale
  have Ppos:0<stationaryGraphPressure g shape z:=by change 0<stationaryGraphPressure g (actualGraphVerticalPhysicalSlope (w n i)) z;rw [sd];exact root.2.1
  have sy:(g z).transpose=g z:=c30rPhysicalSharp_symmetric N Q (p i) (s n) z
  have dd:IsUnit (g z).det:=by
    change IsUnit ((G i (s n)) (actualAxisRepack.symm (t,y))).det
    rw [←(meet n i y yV).2.2 t]
    exact isUnit_iff_ne_zero.mpr ((F n).negative (s n) k y (maps n i y yV)).ne
  have dy:((g z)⁻¹).transpose=(g z)⁻¹:=by rw [Matrix.transpose_nonsing_inv,sy]
  have unit:chartB g z normal normal= -1:=actualGraph_written_same_physical_normal_is_unit g shape z sy dd dy Ppos
  have origin:=c30rTod6_the_same_registered_comparison_angle_on_each_different_filling_is_the_literal_angle_of_its_moving_original_graph_against_one_true_reference_clock
    (A n) (F n) (s n) (P n) (e i) O oo (op n) q (ko qK) qE k g (u n) (fun _=>0) (fun _=>0)
    (uc n) (fun _=>contDiffOn_const) (pos n) (Filter.EventuallyEq.rfl) tile 0
  have Id:c30rTod5TrueComparisonClock ((fun _:C30RBase H=>(0:ℝ))∘(e i).symm) 0=(axisRead 0:SpaceTimeModel→ℝ):=by
    funext v;change axisRead 0 v-0+0=_;rw [sub_zero,add_zero]
  change (((F n).nativeSharp (s n)).registerSameHeight 0 (u n) (uc n) (pos n)).writtenFixedComparisonAngle (fun _=>0)
    (P n q) ((A n).chart (P n q) (P n q)) = -chartB g z normal (graphActualTemporalObserver g
       (c30rTod5TrueComparisonClock ((fun _:C30RBase H=>(0:ℝ))∘(e i).symm) 0) z) at origin
  rw [Id] at origin
  have measuredHere:|chartB g z normal (graphActualTemporalObserver g (axisRead 0) z)|≤m:=by
    have rr:=angle q qK
    rw [origin,abs_neg] at rr
    exact rr
  have price:=useD i (s n,z) zK affine theta normal unit measuredHere
  have one:D i≤∑k:I,D k:=Finset.single_le_sum (fun k _=>Dp k) (Finset.mem_univ i)
  refine ⟨e i,k,g,qE,tile,?_⟩
  change -chartB g z normal (graphActualTemporalObserver g (c30rTod5TrueComparisonClock (w j i) c) z)≤L
  exact (neg_le_abs _).trans (price.trans (one.trans (le_max_right _ _)))

private theorem commonTruePositiveRadius6 {I:Type*}[Fintype I](v:I→ℝ)(vp:∀i,0<v i):
    ∃a>0,a≤1 ∧ ∀i,a≤v i:=by
  classical
  let k:=insert (1:ℝ) (Finset.univ.image v)
  have one:(1:ℝ)∈k:=Finset.mem_insert_self _ _
  have ne:k.Nonempty:=⟨1,one⟩
  let a:=k.min' ne
  have member:a∈k:=Finset.min'_mem _ _
  have positive:0<a:=by
    rcases Finset.mem_insert.mp member with h|h
    · rw [h];norm_num
    · obtain ⟨i,_,vi⟩:=Finset.mem_image.mp h
      rw [←vi];exact vp i
  exact ⟨a,positive,Finset.min'_le _ _ one,
     fun i=>Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (Finset.mem_univ i)))⟩

/-- Pick one common pressure and an upper radius before choosing the
separate radii of ANY of the finitely many true marked inner ends.
Their actual angle ranges give the complete compact inner set, with
the pointwise price in every receiving original chart and throughout
the CLOSED interval 0≤s≤1.  The time is the same actual physical
stationary time at its marked zero events, not a filled surrogate. -/
theorem c30rTod6_one_actual_positive_pressure_controls_the_whole_original_compact_union_of_the_true_marked_inner_spheres_at_all_sharp_parameters_before_the_filling_and_the_sphere_radii_are_chosen
    {I:Type*}[Fintype I]{C:I→Type*}[∀i,TopologicalSpace (C i)][∀i,CompactSpace (C i)]
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:∀i,OpenPartialHomeomorph (C30RBase H) (ℝ×C i))(a:I→ℝ)
    (T:M→ℝ)(Sclock:I→M→ℝ)(Ts:ContMDiffOn STModel RModel ∞ T H.outside)
    (clock:∀t q,T (N.product (t,q)).val=t)(write:∀i,ℝ→C i→M)
    (rangeOK:∀i l,l>a i→∀v:C i,(l,v)∈(e i).target)
    (event:∀i l,l>a i→∀v,(N.product (0,(e i).symm (l,v))).val=write i l v)
    (germ:∀i l,l>a i→∀v,T=ᶠ[𝓝 (N.product (0,(e i).symm (l,v))).val] Sclock i)
    (data:∀i,OriginalCountedEventHasUniformAllTimeCanonicalInverseClock Qe (Sclock i) (write i)):
    ∃d>0,∃α>0,∀r:I→ℝ,(∀i,r i∈Ioo (0:ℝ) d)→
      let path:=fun (i:I)(y:C i)=>(e i).symm (-Real.log (r i),y)
      let K:=⋃i:I,Set.range (path i)
      IsCompact K ∧ ∀q∈K,∀p:C30RBase H,q∈(extChartAt CutModel p).source→∀s∈Icc (0:ℝ) 1,
        α≤graphActualClockSquare (c30rGSharpFromOriginal N Qe p s) (axisRead 0) (c30rTod5OriginalLiftAt H p q 0):=by
  classical
  have one (i:I):∃d>0,∃m>0,∀r∈Ioo (0:ℝ) d,∀y:C i,
       let q:=(e i).symm (-Real.log r,y)
       ∀p:C30RBase H,q∈(extChartAt CutModel p).source→∀s∈Icc (0:ℝ) 1,
         m/r^2≤graphActualClockSquare (c30rGSharpFromOriginal N Qe p s) (axisRead 0) (c30rTod5OriginalLiftAt H p q 0):=
    c30rTod6_the_same_counted_end_uniformly_pays_the_true_affine_time_pressure_on_its_actual_deep_spheres_in_every_receiving_original_chart_for_all_sharp_parameters
      N Qe (e i) (a i) T (Sclock i) Ts clock (write i) (event i) (germ i) (data i)
  choose d dp m mp paid using one
  obtain ⟨δ,δp,δ1,small⟩:=commonTruePositiveRadius6 (fun i=>min (d i) (Real.exp (-a i)))
      (fun i=>lt_min (dp i) (Real.exp_pos _))
  obtain ⟨α,αp,_,amount⟩:=commonTruePositiveRadius6 m mp
  refine ⟨δ,δp,α,αp,?_⟩
  intro r hr path K
  have hl(i:I):a i < -Real.log (r i):=by
    have rs:(r i)<Real.exp (-a i):=((hr i).2.trans_le (small i)).trans_le (min_le_right _ _)
    have ls:Real.log (r i)< -a i:=(Real.log_lt_log (hr i).1 rs).trans_eq (Real.log_exp _)
    linarith only [ls]
  have cont(i:I):Continuous (path i):=(e i).continuousOn_symm.comp_continuous
    (continuous_const.prodMk continuous_id) (fun y=>rangeOK i _ (hl i) y)
  refine ⟨isCompact_iUnion (fun i=>isCompact_range (cont i)),?_⟩
  intro q hq p qp s sp
  obtain ⟨i,y,eq⟩:=Set.mem_iUnion.mp hq
  rw [←eq] at qp ⊢
  have rad:r i ∈ Ioo (0:ℝ) (d i):=⟨(hr i).1,((hr i).2.trans_le (small i)).trans_le (min_le_left _ _)⟩
  have smallrad:r i≤1:=(hr i).2.le.trans δ1
  have sq:(r i)^2≤1:=by nlinarith only [(hr i).1,smallrad,sq_nonneg (1-r i),mul_nonneg (sub_nonneg.mpr smallrad) (add_nonneg (hr i).1.le zero_le_one)]
  have bm:α≤m i/(r i)^2:=(le_div_iff₀ (sq_pos_of_pos rad.1)).mpr
    ((mul_le_of_le_one_right αp.le sq).trans (amount i))
  exact bm.trans (paid i (r i) rad y p qp s sp)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_one_actual_positive_pressure_controls_the_whole_original_compact_union_of_the_true_marked_inner_spheres_at_all_sharp_parameters_before_the_filling_and_the_sphere_radii_are_chosen
#print axioms EMClassification.Tod4.c30rTod6_the_actual_time_observer_on_each_whole_compact_physical_inner_cut_controls_the_moving_graphs_against_the_one_chosen_late_reference_across_different_filling_manifolds
