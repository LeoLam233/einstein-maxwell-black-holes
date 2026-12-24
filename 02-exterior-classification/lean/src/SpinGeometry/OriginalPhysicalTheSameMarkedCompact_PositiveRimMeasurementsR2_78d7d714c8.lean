import C30RSeatSpin.OriginalPhysicalTheSameTrueMarkedCutAndItsPositiveRetainedPageSupplyEveryGeometricInputOfTheFixedContinuationCore
import C30RSeatSpin.OriginalPhysicalTheTwoClosedOriginalCoresKeepTheirSameOneReferenceAngleAcrossEachTrueRim
import C30RSeatSpin.OriginalPhysicalTheActualClosedJoinKeepsItsNativeAngleUpToBothTrueRimFaces
import C30RSeatSpin.OriginalPhysicalTheTwoClosedPhysicalAngleEstimatesFitOneNativeRoomAcrossTheActualJoin
import C30RTod5TheSameActualCompactFillingContinuesFromOneToItsSelectedPositiveCutR5

/-! The genuine compact continuation of §8.4 only needs the two
comparison angles on the ORIGINAL positive marked sphere itself.
Its actual spatial reflection gives the negative measurement.
The closed maximum estimates on the two retained cores and on the
temporal join supply the overlapping native elliptic rooms by
measuring the same normal in the two actual clocks. No uniform
estimate on any additional open rim is an input. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix MeasureTheory
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

set_option maxHeartbeats 0 in
/-- The two actual end angle estimates on the same filled family.
They retain the one true rim and its physical reflected page. -/
def C30RTod2TheActualPositiveMarkedSphereAnglePrices
    {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (δ : ℝ)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (x₀ : B) (KP Mark : Set B) : Prop :=
    ∀ (s : Icc δ (1:ℝ)) (t : ℕ→Icc δ (1:ℝ)) (u : ℕ→B→ᵇℝ),
      s.val<1→Tendsto t atTop (𝓝 s) →
      ∀ (U : ∀ n,C30RTod5ActualNormalizedSharpZero F x₀ (t n).val (u n)),
        let uc (n : ℕ) (p : B) : ContDiffOn ℝ 2 (u n∘(A.chart p).symm) (A.chart p).target :=
          (contMDiffOn_iff_contDiffOn.mp ((U n).1.comp_contMDiffOn (he p))).of_le
            (show (2:ℕ∞ω)≤∞ by simp)
        let angle (n : ℕ) (w : B→ℝ) (x : B) : ℝ :=
          ((F.nativeSharp (t n).val).registerSameHeight 0 (u n) (uc n) (U n).2.2.1).writtenFixedComparisonAngle
            w x (A.chart x x)
        (∃ (n₀ : ℕ) (m : ℝ),1≤m ∧ ∀ n≥n₀,∀ x∈Mark,angle n (fun _=>0) x≤m) ∧
        ∀ (j : ℕ) (ε k : ℝ),|(t j).val-s.val|<ε→0<k→
          (∀ r∈Icc δ (1:ℝ),|r-s.val|<ε→∀ x∈KP,
            k≤actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x ((u j)∘(A.chart x).symm)) →
          ∃ (n₀ : ℕ) (m : ℝ),1≤m ∧ ∀ n≥n₀,∀ x∈Mark,angle n (u j) x≤m


variable {M S I B : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace B]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [Fintype I] {Y : I→Type*} [∀ i,TopologicalSpace (Y i)]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => C30RBase H
local instance : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace

variable [T2Space B] [CompactSpace B] [PreconnectedSpace B] [Nonempty B]
  [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
  [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]

set_option maxHeartbeats 0 in
theorem c30rTod2_the_same_compact_physical_filling_continues_every_positive_parameter_using_only_its_own_positive_marked_boundary_measurements
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (F : C30RTod5ActualSameFillingSharpFamily A) (P : OpenPartialHomeomorph Q B)
    (e : ∀ i,OpenPartialHomeomorph Q (ℝ×Y i)) (c : I→ℝ) {φ : I→ℝ→ℝ}
    (cut : C30RTod5SamePhysicalCutRadius e c φ)
    (high : ∀ i,IsClosed {q : Q|q∈(e i).source ∧ c i≤(e i q).1})
    (sep : Pairwise (Disjoint on (fun i=>(e i).source)))
    (keep : c30rTod5SameOriginalCut e c⊆P.source)
    (ρ : B→B) (ρc : Continuous ρ)
    (raw : ∀ x∈H.outside,c30rOriginalF H x<1)
    (δ η : ℝ) (δ₀ : 0<δ) (δ₁ : δ<1) (η₀ : 0≤η) (small : 2*η+η^2<δ*(1+δ)^3/4)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
      (Icc δ (1:ℝ)×ˢ(A.chart p).target))
    (C : ∀ r∈Icc δ (1:ℝ),C30RTod5PhysicalFutureAffineColumn A F r)
    (Ccont : ∀ p y,y∈(A.chart p).target→Continuous (fun r : Icc δ (1:ℝ)=>(C r.val r.property).v p y))
    (Lor : ∀ r∈Icc δ (1:ℝ),∀ p y,y∈(A.chart p).target→
      ∃ I : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,
        actualFillingPair4 (F.G r p y) a b=graphMinkowskiPair (I a) (I b))
    (initial : ∀ r (R : r∈Icc δ (1:ℝ)),∃ p : B,
      let y := A.chart p p
      let G := (F.nativeSharp r).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1:ℝ),(C r R).v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
    (x₀ : B) (u₁ : B→ᵇℝ) (seed : C30RTod5ActualNormalizedSharpZero F x₀ 1 u₁)
    (T : ℝ) (T₀ : 0≤T)
    (path : ∀ r (R : r∈Icc δ (1:ℝ)),∀ x,
      C30RTod5TrueSharpFilledTimelikeChain A F r (C r R) (-T,x₀) (0,x) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F r (C r R) (0,x) (T,x₀)) :
    let K₀ := c30rTod5SameOriginalCut e c
    let KP := P '' K₀
    let KM := ρ '' KP
    let Band := (interior KP ∪ interior KM)ᶜ
    let L := fun r b=>c30rTod2OriginalStationaryComparisonL D Qe r (P.symm b)
    let Mark := ⋃ i,(fun y : Y i=>P ((e i).symm (c i,y))) '' {y | (c i,y)∈(e i).target}
    (frontier KM=ρ '' frontier KP) →
    (frontier Band=frontier KP ∪ frontier KM) →
    (∀ p∈P.source,∀ q∈P.source,q∈(extChartAt CutModel p).source→
      P q∈(A.chart (P p)).source ∧ A.chart (P p) (P q)=(extChartAt CutModel p) q ∧
      ∀ r∈Icc δ (1:ℝ),∀ a : ℝ,(F.nativeSharp r).metricAt 0 (P p)
          (actualAxisRepack.symm (a,(extChartAt CutModel p) q))=
        c30rGSharpFromOriginal D Qe p r (actualAxisRepack.symm (a,(extChartAt CutModel p) q))) →
    (∀ r∈Icc δ (1:ℝ),C30RTod5TrueStationarySpatialAction A (F.nativeSharp r) 0 ρ) →
    (∀ r∈Icc δ (1:ℝ),∀ u : B→ᵇℝ,C30RTod5ActualNormalizedSharpZero F x₀ r u→∀ x,u (ρ x)=u x) →
    (∀ r∈Icc δ (1:ℝ),∀ u : B→ᵇℝ,C30RTod5ActualNormalizedSharpZero F x₀ r u→
      ∀ i (y : Y i),(c i,y)∈(e i).target →
      let x := P ((e i).symm (c i,y))
      let p := actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x (u∘(A.chart x).symm)
      let N_b := (L r x)^((1:ℝ)/3)/Real.sqrt p
      |N_b-(1+r)/2|≤η ∨ |N_b|≤η) →
    ∀ V : Set B,IsOpen V→Band⊆V→
      (∀ r∈Icc δ (1:ℝ),∀ p y,y∈(A.chart p).target→(A.chart p).symm y∈V→((F.G r p y)⁻¹) 0 0<0) →
    C30RTod2TheActualPositiveMarkedSphereAnglePrices A F δ he x₀ KP Mark →
    ∀ r∈Icc δ (1:ℝ),∃ u,C30RTod5ActualNormalizedSharpZero F x₀ r u ∧
      ∀ x∈KP,0<c30rTod5NativeSharpContactGap F L r u x := by
  intro K₀ KP KM Band L Mark mirror bandEdge read action even sphere V Vo BV time measured
  obtain ⟨Kc,Kconn,Rnon,Po,KPo,Lc,Lp,physical,actualLapse⟩ :=
    c30rTod2_the_same_registered_positive_page_and_its_original_cut_pay_the_continuation_core_geometry_and_the_actual_frontier_lapse
      D Qe A F P (Icc δ (1:ℝ)) (fun s S=>⟨δ₀.le.trans S.1,S.2⟩)
      e c cut high sep keep raw x₀ η read sphere
  obtain ⟨_,_,_,edgeP⟩ :=
    c30rTod2_the_same_original_cut_in_its_real_positive_page_is_connected_and_has_exactly_the_true_comparison_spheres_as_its_frontier
      e c cut high sep P keep
  have Bcompact : IsCompact Band := (isOpen_interior.union isOpen_interior).isClosed_compl.isCompact
  have edgeP₀ : frontier KP=Mark := edgeP
  have edgeB : frontier Band=Mark ∪ ρ '' Mark := by rw [bandEdge,mirror,edgeP₀]
  refine c30rTod5_one_actual_fixed_physical_filling_continues_its_real_maximal_solutions_from_one_to_the_chosen_positive_parameter_cut
    D Qe A F L δ η δ₀ δ₁ η₀ small he hq joint Lor KP P.target Kc Kconn Rnon Po KPo Lc Lp physical
    x₀ u₁ seed actualLapse ?_
  intro s t u sl ts sol
  have U (n : ℕ) : C30RTod5ActualNormalizedSharpZero F x₀ (t n).val (u n) := (sol n).1
  have UC (n : ℕ) (p : B) : ContDiffOn ℝ 2 (u n∘(A.chart p).symm) (A.chart p).target :=
    (contMDiffOn_iff_contDiffOn.mp ((U n).1.comp_contMDiffOn (he p))).of_le (by simp)
  have height (n : ℕ) (x : B) : u n x∈Icc (-T) T := by
    have h := c30rTod5_the_same_two_way_future_sharp_filling_paths_bound_every_normalized_maximal_height
      A F (t n).val (C (t n).val (t n).property) (u n) (u n).continuous (UC n) (U n).2.2.1
      (Lor (t n).val (t n).property) (initial (t n).val (t n).property) x₀ (U n).2.1
      (-T) T (path (t n).val (t n).property) x
    simpa only [neg_neg] using h
  unfold C30RTod2TheActualPositiveMarkedSphereAnglePrices at measured
  obtain ⟨⟨N,M,M₁,rimPrice⟩,corePrice⟩ := measured s t u sl ts U
  obtain ⟨⟨j,ε,k,εp,kp,floor,Nc,Mc,Mc₁,ac⟩,coreObs⟩ :=
    c30rTod2_the_same_late_reference_clock_controls_every_point_of_both_original_closed_cores_and_counts_no_new_physical_rim
      D Qe A F P K₀ cut.compactCut keep raw δ δ₀ δ₁ he joint C Ccont Lor initial s sl t ts x₀ u U
      ρ ρc action (fun n=>even (t n).val (t n).property (u n) (U n)) T T₀ height mirror read
      (fun n x B=>((sol n).2 x B).le) (by
        intro j ε k nj kp lower
        obtain ⟨n,m,m₁,bd⟩ := corePrice j ε k nj kp lower
        refine ⟨n,m,m₁,?_⟩
        intro i I x h
        have xM : x∈Mark := by
          rw [←edgeP₀]
          exact h
        exact bd i I x xM)
  let w₀ : B→ℝ := fun _=>0
  let α (n : ℕ) (x : B) :=
    ((F.nativeSharp (t n).val).registerSameHeight 0 (u n) (UC n) (U n).2.2.1).writtenFixedComparisonAngle
      w₀ x (A.chart x x)
  have aEq (n : ℕ) (x : B) : α n x=α n (ρ x) :=
    (c30rTod2_the_same_actual_reflection_preserves_both_measured_clock_pressures_and_the_normalized_comparison_angle
      A (F.nativeSharp (t n).val) 0 ρ (action (t n).val (t n).property)
      (u n) w₀ (UC n) (fun _=>contDiffOn_const) (U n).2.2.1
      (even (t n).val (t n).property (u n) (U n)) (fun _=>rfl) x x (A.memSource x)).2.2
  have edge₀ : Band\interior Band=frontier Band := by
    rw [frontier,Bcompact.isClosed.closure_eq]
  have bound (n : ℕ) (nn : N≤n) (x : B) (X : x∈Band\interior Band) : α n x≤M := by
    have X₀ : x∈Mark ∪ ρ '' Mark := edgeB ▸ (edge₀ ▸ X)
    rcases X₀ with h|h
    · exact rimPrice n nn x h
    · obtain ⟨q,Qmark,rfl⟩ := h
      exact (aEq n q).symm.trans_le (rimPrice n nn q Qmark)
  obtain ⟨⟨Nb,Mb,Mb₁,ab⟩,_⟩ :=
    c30rTod2_the_same_closed_actual_join_keeps_its_native_temporal_angle_on_all_its_real_faces_and_in_the_interior
      A F δ δ₀ δ₁ he joint C Lor initial s t ts x₀ u U Band Bcompact V Vo BV time T M T₀ M₁ N
      (fun n _ x _=>height n x) bound
  have KPc : IsCompact KP := Kc
  have both : IsClosed (KP∪KM) := KPc.isClosed.union (KPc.image ρc).isClosed
  have cover (x : B) : x∈KP∪KM∨x∈Band := by
    by_cases h : x∈KP∪KM
    · exact Or.inl h
    · exact Or.inr (fun y=>h (y.elim (fun q=>Or.inl (interior_subset q)) (fun q=>Or.inr (interior_subset q))))
  have jointObs :=
    c30rTod2_the_same_two_closed_physical_estimates_give_a_true_native_observer_room_across_every_original_join_without_an_open_rim_price
      A F δ he joint C Lor initial s t ts x₀ u U (KP∪KM) Band V both Vo cover time (u j) (UC j) ε εp
      (fun r R close x X=>kp.trans_le (floor r R close x X)) Nc Nb Mc Mb Mc₁ Mb₁ ac ab
  refine c30rTod5_every_filled_physical_limit_at_a_closed_parameter_is_returned_by_its_true_compact_comparison_charts
    A F δ δ₀ δ₁ he joint Lor s t ts u x₀ U (-T) T height ?_
  intro p y Y
  by_cases x : (A.chart p).symm y∈interior KP∪interior KM
  · exact coreObs p y Y x
  · exact jointObs p y Y (BV x)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_compact_physical_filling_continues_every_positive_parameter_using_only_its_own_positive_marked_boundary_measurements
