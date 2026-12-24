import C30RSeatSpin.OriginalPhysicalTheSameRetainedFilledContactSequenceSelectsOneActualNativeReferenceHeightWithUniformPositiveComparisonPressure
import C30RSeatSpin.OriginalPhysicalTheActualLateReferenceClockAndItsTrueRimProduceTheOriginalCoreObservationsThroughoutTheRelativeBandR2
import C30RSeatSpin.OriginalPhysicalTheSameOneLateReferenceClockHasIdenticalCenteredPressureOnBothActualCopiesWithoutAnotherAdmissibleGraph

/-! Both true retained cores of the identical compact filling use the
same one late reference height of its actual normalized solutions.
Only the positive physical rim has to be measured. Its true reflection
takes the relative reference pressure as well as the measured angle,
without solving a new problem or choosing a new clock on the negative
copy or at the pending endpoint. -/
namespace EMClassification.Tod4
open Set Function Filter Matrix Metric
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

variable {M S B : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace B]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel B]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [IsManifold CutModel ∞ B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => C30RBase H
local instance : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace

theorem c30rTod2_the_same_late_reference_clock_controls_every_point_of_both_original_closed_cores_and_counts_no_new_physical_rim
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (P : OpenPartialHomeomorph Q B) (K₀ : Set Q) (Kc : IsCompact K₀) (keep : K₀⊆P.source)
    (raw : ∀ x∈H.outside,c30rOriginalF H x<1)
    (δ : ℝ) (δ₀ : 0<δ) (δ₁ : δ<1)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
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
    (s : Icc δ (1:ℝ)) (sl : s.val<1) (t : ℕ→Icc δ (1:ℝ)) (ts : Tendsto t atTop (𝓝 s))
    (x₀ : B) (u : ℕ→B→ᵇℝ) (U : ∀ n,C30RTod5ActualNormalizedSharpZero F x₀ (t n).val (u n))
    (ρ : B→B) (ρc : Continuous ρ)
    (action : ∀ r∈Icc δ (1:ℝ),C30RTod5TrueStationarySpatialAction A (F.nativeSharp r) 0 ρ)
    (even : ∀ n x,u n (ρ x)=u n x)
    (T : ℝ) (T₀ : 0≤T) (height : ∀ n x,u n x∈Icc (-T) T) :
    let K := P '' K₀
    let K' := ρ '' K
    let L := fun r b=>c30rTod2OriginalStationaryComparisonL D Qe r (P.symm b)
    let uc := fun n p=>(contMDiffOn_iff_contDiffOn.mp ((U n).1.comp_contMDiffOn (he p))).of_le
      (show (2:ℕ∞ω)≤∞ by simp)
    (frontier K'=ρ '' frontier K) →
    (∀ p∈P.source,∀ q∈P.source,q∈(extChartAt CutModel p).source→
      P q∈(A.chart (P p)).source ∧ A.chart (P p) (P q)=(extChartAt CutModel p) q ∧
      ∀ r∈Icc δ (1:ℝ),∀ a : ℝ,(F.nativeSharp r).metricAt 0 (P p)
          (actualAxisRepack.symm (a,(extChartAt CutModel p) q))=
        c30rGSharpFromOriginal D Qe p r (actualAxisRepack.symm (a,(extChartAt CutModel p) q))) →
    (∀ n,∀ x∈K,0≤c30rTod5NativeSharpContactGap F L (t n).val (u n) x) →
    ((∀ (j : ℕ) (ε k : ℝ),|(t j).val-s.val|<ε→0<k→
       (∀ r∈Icc δ (1:ℝ),|r-s.val|<ε→∀ x∈K,
        k≤actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x ((u j)∘(A.chart x).symm)) →
       ∃ (n₀ : ℕ) (m : ℝ),1≤m ∧ ∀ n≥n₀,∀ x∈frontier K,
         let R := (F.nativeSharp (t n).val).registerSameHeight 0 (u n) (uc n) (U n).2.2.1
         R.writtenFixedComparisonAngle (u j) x (A.chart x x)≤m) →
    (∃ (j : ℕ) (ε k : ℝ),0<ε ∧ 0<k ∧
      (∀ r∈Icc δ (1:ℝ),|r-s.val|<ε→∀ x∈K∪K',
        k≤actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x ((u j)∘(A.chart x).symm)) ∧
      ∃ N : ℕ,∃ M : ℝ,1≤M ∧ ∀ n≥N,∀ x∈K∪K',
        let R := (F.nativeSharp (t n).val).registerSameHeight 0 (u n) (uc n) (U n).2.2.1
        R.writtenFixedComparisonAngle (u j) x (A.chart x x)∈Icc 1 M) ∧
    (∀ p y,y∈(A.chart p).target→(A.chart p).symm y∈interior K∪interior K'→
      Nonempty (C30RTod5ObservedPhysicalComparisonChart A F s.val (fun n=>(t n).val) u p y))) := by
  intro K K' L uc rimEq reads contact physicalRim
  let PP (n : ℕ) : (F.nativeSharp (t n).val).pressureAdmissible 0 (u n) := (U n).2.2.1
  have compact : IsCompact K := Kc.image_of_continuousOn (P.continuousOn.mono keep)
  have compact' : IsCompact K' := compact.image ρc
  obtain ⟨j,ε,k,εp,jc,kp,kPrice⟩ :=
    c30rTod2_the_same_late_filling_contacts_produce_a_single_actual_reference_height_with_positive_centered_pressure_on_a_whole_nearby_band
      D Qe A F P K₀ Kc keep raw δ δ₀.le s sl t ts u uc PP reads contact
  have cp (r : ℝ) (R : r∈Icc δ (1:ℝ)) (near : |r-s.val|<ε) (x : B) (X : x∈K) :
      0<actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x ((u j)∘(A.chart x).symm) :=
    kp.trans_le (kPrice r R near x X)
  have cp' (r : ℝ) (R : r∈Icc δ (1:ℝ)) (near : |r-s.val|<ε) (x : B) (X : x∈K') :
      0<actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x ((u j)∘(A.chart x).symm) := by
    obtain ⟨q,QK,rfl⟩ := X
    rw [←c30rTod2_the_same_even_late_height_has_identical_centered_pressure_under_the_actual_stationary_copy_exchange_at_any_parameter
      A (F.nativeSharp r) 0 ρ (action r R) (u j) (uc j) (even j) q]
    exact cp r R near q QK
  obtain ⟨n₀,m,m₁,bd⟩ := physicalRim j ε k jc kp kPrice
  let angle (n : ℕ) (x : B) :=
    ((F.nativeSharp (t n).val).registerSameHeight 0 (u n) (uc n) (PP n)).writtenFixedComparisonAngle
      (u j) x (A.chart x x)
  have aEq (n : ℕ) (x : B) : angle n x=angle n (ρ x) :=
    (c30rTod2_the_same_actual_reflection_preserves_both_measured_clock_pressures_and_the_normalized_comparison_angle
      A (F.nativeSharp (t n).val) 0 ρ (action (t n).val (t n).property)
      (u n) (u j) (uc n) (uc j) (PP n) (even n) (even j) x x (A.memSource x)).2.2
  have edge (K₁ : Set B) (Cl : IsClosed K₁) : K₁\interior K₁=frontier K₁ := by
    rw [frontier,Cl.closure_eq]
  have positive :=
    c30rTod2_the_one_actual_late_core_reference_and_its_measured_rim_pay_all_the_native_continuation_observations
      A F δ δ₀ δ₁ he joint C Ccont Lor initial s t ts x₀ u U K compact j ε jc cp T T₀
      (fun n x _=>height n x) m m₁ n₀
      (fun n N x X=>bd n N x (edge K compact.isClosed ▸ X))
  have bdr : ∀ n≥n₀,∀ x∈K'\interior K',angle n x≤m := by
    intro n N x X
    have X' : x∈ρ '' frontier K := rimEq ▸ (edge K' compact'.isClosed ▸ X)
    obtain ⟨q,QK,rfl⟩ := X'
    exact (aEq n q).symm.trans_le (bd n N q QK)
  have negative :=
    c30rTod2_the_one_actual_late_core_reference_and_its_measured_rim_pay_all_the_native_continuation_observations
      A F δ δ₀ δ₁ he joint C Ccont Lor initial s t ts x₀ u U K' compact' j ε jc cp' T T₀
      (fun n x _=>height n x) m m₁ n₀ bdr
  have floor (r : ℝ) (R : r∈Icc δ (1:ℝ)) (near : |r-s.val|<ε) (x : B) (X : x∈K∪K') :
      k≤actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x ((u j)∘(A.chart x).symm) := by
    rcases X with h|h
    · exact kPrice r R near x h
    · obtain ⟨q,QK,rfl⟩ := h
      rw [←c30rTod2_the_same_even_late_height_has_identical_centered_pressure_under_the_actual_stationary_copy_exchange_at_any_parameter
        A (F.nativeSharp r) 0 ρ (action r R) (u j) (uc j) (even j) q]
      exact kPrice r R near q QK
  obtain ⟨N₀,M₀,m₀,H₀⟩ := positive.1
  obtain ⟨N₁,M₁,m₁',H₁⟩ := negative.1
  refine ⟨⟨j,ε,k,εp,kp,floor,max N₀ N₁,max M₀ M₁,m₀.trans (le_max_left _ _),?_⟩,?_⟩
  · intro n hn x X
    change angle n x∈Icc 1 (max M₀ M₁)
    rcases X with h|h
    · have hx := H₀ n ((le_max_left _ _).trans hn) x h
      exact ⟨hx.1,hx.2.trans (le_max_left _ _)⟩
    · have hx := H₁ n ((le_max_right _ _).trans hn) x h
      exact ⟨hx.1,hx.2.trans (le_max_right _ _)⟩
  · intro p y Y X
    exact X.elim (positive.2 p y Y) (negative.2 p y Y)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_late_reference_clock_controls_every_point_of_both_original_closed_cores_and_counts_no_new_physical_rim

