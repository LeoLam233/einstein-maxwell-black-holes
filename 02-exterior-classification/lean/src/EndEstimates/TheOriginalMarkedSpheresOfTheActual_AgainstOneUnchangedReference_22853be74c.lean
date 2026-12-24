import C30RTod6EveryActualMovingFillingNeedsOnlyTheMeasuredAffineAnglesOfItsGenuineMarksToPayAllTheLateReferenceAnglesOnTheWholeTrueInnerComparisonBoundary
import C30RSeatSpin.OriginalPhysicalTheSameActualCutOnTheTrueRetainedPageHasExactlyItsPhysicalComparisonSpheresR2
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.SpinClifford Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local instance c30rTod6MarkedCoreDisjointBoundaryChartKZ : ChartedSpace SpaceModel (C30RBase H):=H.actualOrbitChartedSpace

local instance c30rTod6MarkedCoreDisjointBoundarySmoothKZ : IsManifold CutModel ∞ (C30RBase H):=H.actualOrbitIsManifold

/-- Extract the exact partition on the original quotient itself. The AF sphere used for the observer is the one omitted from the union of inner marks. -/
theorem c30rTod6_the_actual_comparison_cut_minus_its_timelike_outer_sphere_has_every_remaining_frontier_point_on_its_same_compact_marked_inner_spheres
    {X I:Type*}[TopologicalSpace X][T2Space X][Fintype I]{Y:Option I→Type*}
    [∀j,TopologicalSpace (Y j)][∀i:I,CompactSpace (Y (some i))]
    (e:∀j,OpenPartialHomeomorph X (ℝ×Y j))(c:Option I→ℝ){φ:Option I→ℝ→ℝ}
    (C:C30RTod5SamePhysicalCutRadius e c φ)
    (high:∀j,IsClosed {q:X|q∈(e j).source ∧ c j≤(e j q).1})
    (sep:Pairwise (Disjoint on (fun j=>(e j).source)))
    (atCut:∀(j:Option I)(y:Y j),(c j,y)∈(e j).target)
    (Kout:Set X)(out:∀y:Y none,(e none).symm (c none,y)∈Kout):
    let K:=c30rTod5SameOriginalCut e c
    let M:=⋃i:I,Set.range (fun y:Y (some i)=>(e (some i)).symm (c (some i),y))
    IsCompact M ∧ M⊆K ∧ (K \ interior K) \ Kout ⊆ M :=by
  classical
  intro K M
  let idP:OpenPartialHomeomorph X X:=(Homeomorph.refl X).toOpenPartialHomeomorph
  have all:=c30rTod2_the_same_original_cut_in_its_real_positive_page_is_connected_and_has_exactly_the_true_comparison_spheres_as_its_frontier
     e c C high sep idP (fun q _=>show q∈(univ:Set X) from mem_univ _)
  have img:idP '' K=K:=by
    ext q
    constructor
    · rintro ⟨p,h,rfl⟩;exact h
    · intro h;exact ⟨q,h,rfl⟩
  have frontierEq:frontier K=⋃j:Option I,(fun y:Y j=>(e j).symm (c j,y)) '' {y|(c j,y)∈(e j).target}:=by
    have atId:frontier (idP '' K)=⋃j:Option I,(fun y:Y j=>(e j).symm (c j,y)) '' {y|(c j,y)∈(e j).target}:=all.2.2.2
    rwa [img] at atId
  have fc:frontier K⊆K:=by
    intro q hq
    exact (show closure K=K from C.compactCut.isClosed.closure_eq) ▸ hq.1
  refine ⟨isCompact_iUnion (fun i=>isCompact_range ((e (some i)).continuousOn_symm.comp_continuous
      (continuous_const.prodMk continuous_id) (atCut (some i)))),?_,?_⟩
  · intro q hq
    obtain ⟨i,y,rfl⟩:=mem_iUnion.mp hq
    apply fc
    rw [frontierEq]
    exact mem_iUnion.mpr ⟨some i,y,atCut _ y,rfl⟩
  · rintro q ⟨⟨qK,qn⟩,notOuter⟩
    have front:q∈frontier K:=⟨subset_closure qK,qn⟩
    rw [frontierEq] at front
    obtain ⟨j,y,yt,rfl⟩:=mem_iUnion.mp front
    cases j with
    | none=>exact (notOuter (out y)).elim
    | some i=>exact mem_iUnion.mpr ⟨i,y,rfl⟩

/-- The exterior boundary need not be assigned a shrinking inner-end observer. On the original compact inner spheres the physical affine clock is already uniformly temporal. The measured normals only occur at the roots that actually exist on each moving page. -/
theorem c30rTod6_the_true_late_reference_angle_on_the_entire_remaining_boundary_of_a_comparison_core_is_paid_by_the_native_time_observations_of_its_actual_finitely_many_inner_spheres
   (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
   (raw:∀x∈H.outside,c30rOriginalF H x<1)
   {I:Type*}[Fintype I]{Y:I→Type*}(foot:∀i,Y i→C30RBase H)
   (K O Kout:Set (C30RBase H))(kc:IsCompact (⋃i,Set.range (foot i)))
   (oo:IsOpen O)(ko:K⊆O)(sub:(⋃i,Set.range (foot i))⊆K)
   (rim:(K \ interior K) \ Kout ⊆ ⋃i,Set.range (foot i))
   (B:ℕ→Type*)[∀n,TopologicalSpace (B n)][∀n,T2Space (B n)][∀n,CompactSpace (B n)]
   [∀n,ChartedSpace SpaceModel (B n)][∀n,IsManifold CutModel ∞ (B n)]
   (A:∀n,ActualSpatialMetricAtlas (B n))(F:∀n,C30RTod5ActualSameFillingSharpFamily (A n))
   (P:∀n,OpenPartialHomeomorph (C30RBase H) (B n))(h:ℕ)
   (op:∀n,h≤n→O⊆(P n).source)
   (pi:∀n,ContMDiffOn CutModel CutModel ∞ (P n).symm (P n).target)
   (ac:∀n k,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ ((A n).chart k).symm ((A n).chart k).target)
   (s:ℕ→ℝ)(sI:∀n,s n∈Icc (0:ℝ) 1)(base:∀n,B n)
   (u:∀n,B n→ᵇℝ)(sol:∀n,C30RTod5ActualNormalizedSharpZero (F n) (base n) (s n) (u n))
   (height:ℝ)(prices:∀n,h≤n→∀p∈K,|u n (P n p)|≤height)
   (read:∀n,h≤n→∀p∈K,∀q∈O,q∈(extChartAt CutModel p).source→
       P n q∈((A n).chart (P n p)).source ∧ (A n).chart (P n p) (P n q)=(extChartAt CutModel p) q ∧
       ∀t:ℝ,(F n).G (s n) (P n p) ((extChartAt CutModel p) q)=c30rGSharpFromOriginal N Q p (s n) (actualAxisRepack.symm (t,(extChartAt CutModel p) q)))
   (j:ℕ)(hj:h≤j)(c:ℝ)(ws:ContMDiffOn CutModel RModel ∞ (fun q=>u j (P j q)) O)
   (a:ℝ)(ap:0<a)
   (aff:∀q∈(⋃i,Set.range (foot i)),∀p:C30RBase H,q∈(extChartAt CutModel p).source→∀r∈Icc (0:ℝ) 1,
       a≤graphActualClockSquare (c30rGSharpFromOriginal N Q p r) (axisRead 0) (c30rTod5OriginalLiftAt H p q 0)):
   let smoothC:=fun (n:ℕ)(p:B n)=>contMDiffOn_iff_contDiffOn.mp ((sol n).1.comp_contMDiffOn (ac n p))
   let uc:∀n (p:B n),ContDiffOn ℝ 2 (u n∘((A n).chart p).symm) ((A n).chart p).target:=fun n p=>(smoothC n p).of_le (by simp)
   let reg:=fun n=>((F n).nativeSharp (s n)).registerSameHeight 0 (u n) (uc n) (sol n).2.2.1
   (∀i,∃m≥0,∀ᶠn in atTop,∀y:Y i, |(reg n).writtenFixedComparisonAngle (fun _=>0) (P n (foot i y))
        ((A n).chart (P n (foot i y)) (P n (foot i y)))|≤m)→
   (∃l>0,∀ᶠn in atTop,∀q∈K,∃(E:OpenPartialHomeomorph (C30RBase H) SpaceModel)(k:B n)(g:Cov2)(t:ℝ),
      q∈E.source ∧ C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (P n) O E k g ∧
      l≤graphActualClockSquare g (c30rTod5TrueComparisonClock ((fun x=>u j (P j x))∘E.symm) c) (actualAxisRepack.symm (t,E q)))→
    ∃m≥1,∀ᶠn in atTop,∀q∈(K \ interior K) \ Kout,
     ∃(E:OpenPartialHomeomorph (C30RBase H) SpaceModel)(k:B n)(g:Cov2),
       q∈E.source ∧ C30RTod6OneTrueUnchangedChartOfThisMovingFilling (A n) (F n) (s n) (P n) O E k g ∧
       c30rTod6MovingOriginalGraphAndFixedClockAngle E g (fun x=>u n (P n x)) (fun x=>u j (P j x)) q c≤m:=by
  classical
  intro us uc reg actual
  rintro ⟨l,lp,floor⟩
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hj
  let tail:=fun n:ℕ=>h+n
  have lateIndex(n:ℕ):h≤tail n:=Nat.le_add_right _ _
  have co:Tendsto tail atTop atTop:=tendsto_atTop.mpr (fun b=>
    (eventually_ge_atTop b).mono (fun n hn=>hn.trans (Nat.le_add_left n h)))
  choose amount pos rates using actual
  let m:=∑i,amount i
  have mp:0≤m:=Finset.sum_nonneg (fun i _=>pos i)
  have all:∀ᶠn in atTop,∀i,∀y:Y i,|(reg n).writtenFixedComparisonAngle (fun _=>0) (P n (foot i y))
      ((A n).chart (P n (foot i y)) (P n (foot i y)))|≤amount i := Filter.eventually_all.mpr rates
  have onSphere : ∀ᶠ n in atTop,∀q∈(⋃i,Set.range (foot i)),
        |(reg n).writtenFixedComparisonAngle (fun _=>0) (P n q) ((A n).chart (P n q) (P n q))|≤m:=by
    filter_upwards [all] with n price q hq
    obtain ⟨i,y,rfl⟩:=mem_iUnion.mp hq
    exact (price i y).trans (Finset.single_le_sum (fun i _=>pos i) (Finset.mem_univ i))
  obtain ⟨L,Lp,whole⟩:=
    c30rTod6_the_actual_time_observer_on_each_whole_compact_physical_inner_cut_controls_the_moving_graphs_against_the_one_chosen_late_reference_across_different_filling_manifolds
       N Q raw (⋃i,Set.range (foot i)) O kc oo (sub.trans ko) (fun n=>B (tail n)) (fun n=>A (tail n)) (fun n=>F (tail n)) (fun n=>P (tail n))
       (fun n=>op _ (lateIndex n)) (fun n=>pi (tail n)) (fun n=>ac (tail n)) (fun n=>s (tail n)) (fun n=>sI (tail n))
       (fun n=>u (tail n)) (fun n=>us (tail n)) (fun n=>uc (tail n)) (fun n=>(sol (tail n)).2.2.1) height
       (fun n q hq=>prices _ (lateIndex n) q (sub hq)) k c ws (fun n p hp q qo qe=>read _ (lateIndex n) p (sub hp) q qo qe) a l m ap lp mp
       (fun _ _ q hq psrc r hR=>aff q hq _ psrc r hR)
       (co.eventually (floor.mono (fun n fn q hq=> fn q (sub hq))))
       (co.eventually onSphere)
  obtain ⟨n₀,paid⟩:=eventually_atTop.mp whole
  refine ⟨L,Lp,eventually_atTop.mpr ⟨h+n₀,?_⟩⟩
  intro n hn q qk
  obtain ⟨n',rfl⟩:=Nat.exists_eq_add_of_le ((Nat.le_add_right h n₀).trans hn)
  exact paid n' (Nat.le_of_add_le_add_left hn) q (rim qk)
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_comparison_cut_minus_its_timelike_outer_sphere_has_every_remaining_frontier_point_on_its_same_compact_marked_inner_spheres
#print axioms EMClassification.Tod4.c30rTod6_the_true_late_reference_angle_on_the_entire_remaining_boundary_of_a_comparison_core_is_paid_by_the_native_time_observations_of_its_actual_finitely_many_inner_spheres
