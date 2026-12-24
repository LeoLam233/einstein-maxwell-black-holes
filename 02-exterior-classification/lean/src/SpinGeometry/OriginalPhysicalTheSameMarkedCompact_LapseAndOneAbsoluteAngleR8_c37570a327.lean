import C30RSeatSpin.OriginalPhysicalTheSameActualCutOnTheTrueRetainedPageHasExactlyItsPhysicalComparisonSpheresR2
import C30RSeatSpin.OriginalPhysicalTheSameMarkedCompactFillingContinuesFromOnlyItsTruePositiveRimMeasurementsR2
import C30RSeatSpin.OriginalPhysicalTheSameFiniteMarkedRimBookPaysBothContinuationAnglesFromOnlyItsMeasuredAffineAnglesR3
import C30RTod5TheTrueWrittenAffineClockMeasuresItsExactInverseTimeEntryAndEveryActualComparisonMargin
import C30RTod5TheOriginalCarriedAndJoinedTemporalNormalsMakeOneSmoothPhysicalFutureColumnR3

/-! Only one angle per original boundary point is measured. The
literal temporal join already gives positive zero-height pressure at
every original rim for every parameter of the band, including those
not yet solved. On the same native metric, polarizing the conormal of
the actual late reference graph buys the second reference angle. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix MeasureTheory
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open Tod3.SpinWeak

theorem c30rTod2_the_original_temporal_slot_at_one_true_native_center_pays_its_literal_zero_height_pressure
    {B : Type*} [TopologicalSpace B] (A : ActualSpatialMetricAtlas B)
    (F : C30RTod5ActualSameFillingSharpFamily A) (r : ℝ) (x : B)
    (h : ((F.G r x (A.chart x x))⁻¹) 0 0<0) :
    0<actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x
      ((fun _=>0)∘(A.chart x).symm) := by
  let w : B→ℝ := fun _=>0
  let y := A.chart x x
  let z : SpaceTimeModel := actualFillingNativeADMRead x y
  have yt : y∈(A.chart x).target := (A.chart x).map_source (A.memSource x)
  have yx : (A.chart x).symm y=x := (A.chart x).left_inv (A.memSource x)
  have wc : ∀ p,ContDiffOn ℝ 2 (w∘(A.chart p).symm) (A.chart p).target :=
    fun _=>contDiffOn_const
  have c₀ : c30rTod5TrueComparisonClock (w∘(A.chart x).symm) 0=
      (axisRead 0 : SpaceTimeModel→ℝ) := by
    funext a
    simp only [c30rTod5TrueComparisonClock,w,Function.comp_apply,sub_zero,add_zero]
  have p := c30rTod5_the_fixed_comparison_clocks_actual_pressure_is_the_same_centered_native_pressure_at_every_height_and_every_chart
    A (F.nativeSharp r) 0 w wc x y yt 0 0
  have v : graphActualClockSquare ((F.nativeSharp r).metricAt 0 x) (axisRead 0) z=
      actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x (w∘(A.chart x).symm) := by
    simpa only [yx,c₀,z,actualFillingNativeADMRead] using p
  change 0<actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x (w∘(A.chart x).symm)
  rw [←v,c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric,
    F.nativeSharpReadsAllOriginalMetricSlots r 0 x y]
  exact neg_pos.mpr h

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
theorem c30rTod2_the_same_genuine_marked_compact_filling_continues_every_positive_parameter_using_its_actual_boundary_lapse_and_only_one_measured_absolute_angle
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
    (anchor : ∃ p : B,∀ s : Icc δ (1:ℝ),
      let y := A.chart p p
      let M := F.G s.val p y
      (C s.val s.property).v p y=c30rTod5ActualUnitTimeSpatialColumn M ∧ (M⁻¹) 0 0<0 ∧ M 0 0<0)
    (x₀ : B) (u₁ : B→ᵇℝ) (seed : C30RTod5ActualNormalizedSharpZero F x₀ 1 u₁)
    (T : ℝ)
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
    (∀ i,∃ m≥1,∀ r∈Icc δ (1:ℝ),∀ u : B→ᵇℝ,
      ∀ (U : C30RTod5ActualNormalizedSharpZero F x₀ r u),
      ∀ y : Y i,(c i,y)∈(e i).target →
      let x := P ((e i).symm (c i,y))
      let uc (p : B) : ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target :=
        (contMDiffOn_iff_contDiffOn.mp (U.1.comp_contMDiffOn (he p))).of_le
          (show (2:ℕ∞ω)≤∞ by simp)
      |((F.nativeSharp r).registerSameHeight 0 u uc U.2.2.1).writtenFixedComparisonAngle
        (fun _=>0) x (A.chart x x)|≤m) →
    ∀ r∈Icc δ (1:ℝ),∃ u,C30RTod5ActualNormalizedSharpZero F x₀ r u ∧
      ∀ x∈KP,0<c30rTod5NativeSharpContactGap F L r u x := by
  intro K₀ KP KM Band L Mark mirror bandEdge read action even sphere V Vo BV time once
  have initial (r : ℝ) (R : r∈Icc δ (1:ℝ)) : ∃ p : B,
      let y := A.chart p p
      let G := (F.nativeSharp r).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1:ℝ),(C r R).v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0 := by
    obtain ⟨p,atP⟩ := anchor
    refine ⟨p,?_⟩
    let y:=A.chart p p
    let G:=(F.nativeSharp r).metricAt 0 p
    let z:=actualFillingNativeADMRead p y
    let W:=actualAxisRepack.symm ((1:ℝ),(C r R).v p y)
    have inside:y∈(A.chart p).target:=(A.chart p).map_source (A.memSource p)
    have metr:G z=F.G r p y:=F.nativeSharpReadsAllOriginalMetricSlots r 0 p y
    have du:IsUnit (G z).det:=by rw [metr]; exact isUnit_iff_ne_zero.mpr (F.negative r p y inside).ne
    have sy:(G z).transpose=G z:=by rw [metr]; exact F.symmetric r p y inside
    have raw:((G z)⁻¹) 0 0<0 ∧ G z 0 0<0:=by
      rw [metr]
      exact (atP ⟨r,R⟩).2
    have w0:W=actualAxisRepack.symm ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn (G z)):=by
      change actualAxisRepack.symm ((1:ℝ),(C r R).v p y)=_
      rw [metr,(atP ⟨r,R⟩).1]
    have sq:chartB G z (eAxis 0) (eAxis 0)=G z 0 0:=by rw [chartB_eval]; simp [eAxis]
    have pair:=c30rTod5_actual_unit_time_column_pairs_as_the_original_clock_not_as_the_Killing_vector G z du raw.1.ne (eAxis 0)
    have sm:chartB G z W (eAxis 0)=chartB G z (eAxis 0) W:=
      c30rLead14_written_symm_of_same_matrix G z W (eAxis 0)
        (fun i j=>(congrArg (fun m : Matrix Ix4 Ix4 ℝ=>m i j) sy).symm)
    refine ⟨sq.trans_lt raw.2,?_⟩
    change chartB G z W (eAxis 0)<0
    rw [sm,w0,pair]
    exact div_neg_of_pos_of_neg (show 0<(eAxis 0) 0 by simp [eAxis]) raw.1
  have one : (1:ℝ)∈Icc δ (1:ℝ) := ⟨δ₁.le,le_rfl⟩
  have uc₁ (p : B) : ContDiffOn ℝ 2 (u₁∘(A.chart p).symm) (A.chart p).target :=
    (contMDiffOn_iff_contDiffOn.mp (seed.1.comp_contMDiffOn (he p))).of_le (by simp)
  have T₀ : 0≤T := by
    have h := c30rTod5_the_same_two_way_future_sharp_filling_paths_bound_every_normalized_maximal_height
      A F 1 (C 1 one) (u₁:B→ℝ) u₁.continuous uc₁ seed.2.2.1 (Lor 1 one) (initial 1 one)
      x₀ seed.2.1 (-T) T (path 1 one) x₀
    simpa only [seed.2.1,neg_neg] using h.2
  let rim (i : I) : Set B :=
    (fun y : Y i=>P ((e i).symm (c i,y))) '' {y | (c i,y)∈(e i).target}
  have marks : Mark=⋃ i,rim i := rfl
  obtain ⟨Kc,_,_,edgeP⟩ :=
    c30rTod2_the_same_original_cut_in_its_real_positive_page_is_connected_and_has_exactly_the_true_comparison_spheres_as_its_frontier
      e c cut high sep P keep
  have edge : frontier KP=Mark := edgeP
  have Mcompact : IsCompact Mark := by
    have hf : IsCompact (frontier KP) := isClosed_frontier.isCompact
    exact edge ▸ hf
  have Kclosed : IsClosed KP := (show IsCompact KP from Kc).isClosed
  have Msub : Mark⊆KP := by
    intro x hx
    have hf : x∈frontier KP := by rw [edge]; exact hx
    have hc : x∈closure KP := hf.1
    rwa [Kclosed.closure_eq] at hc
  have edgeB : frontier Band=Mark∪ρ '' Mark := by rw [bandEdge,mirror,edge]
  have Bclosed : IsClosed Band := (isOpen_interior.union isOpen_interior).isClosed_compl
  have P₀ : ∀ r∈Icc δ (1:ℝ),∀ x∈Mark,
      0<actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x
        ((fun _=>0)∘(A.chart x).symm) := by
    intro r R x X
    have fx : x∈frontier Band := by rw [edgeB]; exact Or.inl X
    have xB : x∈Band := by
      have hc : x∈closure Band := fx.1
      rwa [Bclosed.closure_eq] at hc
    have xV : x∈V := BV xB
    have target : A.chart x x∈(A.chart x).target :=
      (A.chart x).map_source (A.memSource x)
    have readx : (A.chart x).symm (A.chart x x)=x := (A.chart x).left_inv (A.memSource x)
    have atV : (A.chart x).symm (A.chart x x)∈V := by rw [readx]; exact xV
    exact c30rTod2_the_original_temporal_slot_at_one_true_native_center_pays_its_literal_zero_height_pressure
      A F r x (time r R x (A.chart x x) target atV)
  have pay : C30RTod2TheActualPositiveMarkedSphereAnglePrices A F δ he x₀ KP Mark := by
    change C30RTod2TheActualPositiveMarkedSphereAnglePrices A F δ he x₀ KP (⋃ i,rim i)
    exact c30rTod2_the_actual_finite_original_positive_marked_frontier_pays_both_continuation_angles_from_its_same_roots_one_absolute_affine_observation_on_each_real_rim
      A F δ he joint Lor x₀ KP rim Mcompact Msub P₀ (by
        intro s t u sl ts U uc i
        obtain ⟨m,mp,estimate⟩:=once i
        refine ⟨0,m,mp,?_⟩
        intro n _ x X
        obtain ⟨y,Y,rfl⟩:=X
        exact estimate (t n).val (t n).property (u n) (U n) y Y)
  exact c30rTod2_the_same_compact_physical_filling_continues_every_positive_parameter_using_only_its_own_positive_marked_boundary_measurements
    D Qe A F P e c cut high sep keep ρ ρc raw δ η δ₀ δ₁ η₀ small he hq joint C Ccont
    Lor initial x₀ u₁ seed T T₀ path mirror bandEdge read action even sphere V Vo BV time pay

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_original_temporal_slot_at_one_true_native_center_pays_its_literal_zero_height_pressure
#print axioms EMClassification.Tod4.c30rTod2_the_same_genuine_marked_compact_filling_continues_every_positive_parameter_using_its_actual_boundary_lapse_and_only_one_measured_absolute_angle
