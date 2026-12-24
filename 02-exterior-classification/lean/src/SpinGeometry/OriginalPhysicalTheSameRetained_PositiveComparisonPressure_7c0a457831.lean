import C30RSeatSpin.OriginalPhysicalOneFixedTrueComparisonCoreChoosesItsOwnFiniteOriginalClosedChartTubesWithoutMovingTheOrbitLabelsR3
import C30RSeatSpin.OriginalPhysicalTheSameActualRetainedFilledPageSuppliesItsOriginalComparisonLAndAllTrueUnchangedContactRoomsR6
import C30RTod5TheFixedActualComparisonHeightReadsTheSameTemporalPressureInEveryPhysicalChartR2
import C30RTod5OneLateTrueGraphMakesItsOwnTemporalClockAcrossTheWholeCompactSharpFamilyR5

namespace EMClassification.Tod4
open Set Function Filter Matrix Metric
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

variable {M S B : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace B]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel B]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S] [IsManifold CutModel ∞ B]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => C30RBase H
local instance : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace

private theorem c30rTod2_the_true_written_reference_pressure_depends_only_on_its_written_pointwise_four_matrix
    (G G' : Cov2) (w : SpaceModel→ℝ) (c : ℝ) (z : SpaceTimeModel) (eq : G z=G' z) :
    graphActualClockSquare G (c30rTod5TrueComparisonClock w c) z=
      graphActualClockSquare G' (c30rTod5TrueComparisonClock w c) z := by
  unfold graphActualClockSquare graphActualClockGradient
  rw [eq]

/-- No separate lower lapse or temporal background is supplied.
The positive contact coefficient of each true actual graph bounds
its pressure on the same compact retained region. The original
rank-family formula then chooses one genuine late member as the
reference clock in every written chart on that core. -/
theorem c30rTod2_the_same_late_filling_contacts_produce_a_single_actual_reference_height_with_positive_centered_pressure_on_a_whole_nearby_band
    (D : RestActualOriginalPhysicalEndReceipt H τ) (Qe : ActualNormalizedErnstPotentials H)
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (P : OpenPartialHomeomorph Q B) (K : Set Q) (Kc : IsCompact K) (keep : K⊆P.source)
    (raw : ∀ x∈H.outside,c30rOriginalF H x<1)
    (δ : ℝ) (δ₀ : 0≤δ) (s : Icc δ (1:ℝ)) (s₁ : s.val<1)
    (t : ℕ→Icc δ (1:ℝ)) (lim : Tendsto t atTop (𝓝 s))
    (u : ℕ→B→ᵇℝ) (UC : ∀ n p,ContDiffOn ℝ 2 (u n∘(A.chart p).symm) (A.chart p).target)
    (paid : ∀ n,(F.nativeSharp (t n).val).pressureAdmissible 0 (u n)) :
    let L : ℝ→B→ℝ := fun r b=>c30rTod2OriginalStationaryComparisonL D Qe r (P.symm b)
    (∀ p∈P.source,∀ q∈P.source,q∈(extChartAt CutModel p).source→
      P q∈(A.chart (P p)).source ∧ A.chart (P p) (P q)=(extChartAt CutModel p) q ∧
      ∀ r∈Icc δ (1:ℝ),∀ a : ℝ,(F.nativeSharp r).metricAt 0 (P p)
          (actualAxisRepack.symm (a,(extChartAt CutModel p) q))=
        c30rGSharpFromOriginal D Qe p r (actualAxisRepack.symm (a,(extChartAt CutModel p) q))) →
    (∀ n,∀ x∈P '' K,0≤c30rTod5NativeSharpContactGap F L (t n).val (u n) x) →
    ∃ n ε k,0<ε ∧ |(t n).val-s.val|<ε ∧ 0<k ∧
      ∀ r∈Icc δ (1:ℝ),|r-s.val|<ε→∀ x∈P '' K,
        k≤actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x ((u n)∘(A.chart x).symm) := by
  classical
  intro L reads contact
  letI : T2Space Q := H.actualOutsideOrbitT2
  obtain ⟨I,E,EC,Es,EQ,cover,tubes⟩ :=
    c30rTod2_one_original_compact_core_produces_its_finite_true_chart_tubes_in_its_fixed_open_buffer
      (H:=H) K P.source Kc P.open_source keep 0 0
  let p (i : I) := i.val.val
  let e (i : I) := extChartAt CutModel (p i)
  let V (i : I) := actualAxisRepack.symm '' (Icc (0:ℝ) 0×ˢE i)
  have Vc (i : I) : IsCompact (V i) := (tubes i).1
  have src (i : I) (z : SpaceTimeModel) (Z : z∈V i) : c30rInsideSource H (p i) z :=
    ((tubes i).2 z Z).1
  have norm (i : I) (z : SpaceTimeModel) (Z : z∈V i) :
      c30rOriginalF H (c30rSourceRoom D (p i) z)<1 := by
    apply raw
    unfold c30rSourceRoom
    exact (D.product _).property
  let w (n : ℕ) (i : I) := (u n : B→ℝ)∘(A.chart (P (p i))).symm
  have room (i : I) (y : SpaceModel) (Y : y∈E i) :
      let b := P ((e i).symm y)
      b∈(A.chart (P (p i))).source ∧ A.chart (P (p i)) b=y ∧
      ∀ r∈Icc δ (1:ℝ),∀ a : ℝ,(F.nativeSharp r).metricAt 0 (P (p i)) (actualAxisRepack.symm (a,y))=
        c30rGSharpFromOriginal D Qe (p i) r (actualAxisRepack.symm (a,y)) := by
    have yE := Es i Y
    have s := reads (p i) (keep i.val.property) ((e i).symm y) (keep (EQ i y Y)) ((e i).map_target yE)
    change P ((e i).symm y)∈(A.chart (P (p i))).source ∧
      A.chart (P (p i)) (P ((e i).symm y))=e i ((e i).symm y) ∧
      ∀r∈Icc δ (1:ℝ),∀ a : ℝ,(F.nativeSharp r).metricAt 0 (P (p i))
        (actualAxisRepack.symm (a,e i ((e i).symm y)))=
        c30rGSharpFromOriginal D Qe (p i) r (actualAxisRepack.symm (a,e i ((e i).symm y))) at s
    rwa [(e i).right_inv yE] at s
  have centered (n : ℕ) (i : I) (y : SpaceModel) (Y : y∈E i) (r : ℝ)
      (R : r∈Icc δ (1:ℝ)) (c a : ℝ) :
      let z := actualAxisRepack.symm (a,y)
      let x := P ((e i).symm y)
      graphActualClockSquare (c30rGSharpFromOriginal D Qe (p i) r)
        (c30rTod5TrueComparisonClock (w n i) c) z=
      actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x ((u n)∘(A.chart x).symm) := by
    intro z x
    have pY := room i y Y
    have Y' : y∈(A.chart (P (p i))).target :=
      pY.2.1 ▸ (A.chart (P (p i))).map_source pY.1
    have back : (A.chart (P (p i))).symm y=x := by
      rw [←pY.2.1,(A.chart (P (p i))).left_inv pY.1]
    have p₀ := c30rTod5_the_fixed_comparison_clocks_actual_pressure_is_the_same_centered_native_pressure_at_every_height_and_every_chart
      A (F.nativeSharp r) 0 (u n) (UC n) (P (p i)) y Y' c a
    have pt := c30rTod2_the_true_written_reference_pressure_depends_only_on_its_written_pointwise_four_matrix
      ((F.nativeSharp r).metricAt 0 (P (p i))) (c30rGSharpFromOriginal D Qe (p i) r) (w n i) c z (pY.2.2 r R a)
    exact pt.symm.trans (by simpa only [back] using p₀)
  have tReal : Tendsto (fun n=>(t n).val) atTop (𝓝 s.val) :=
    by simpa only [Function.comp_def] using continuous_subtype_val.continuousAt.tendsto.comp lim
  let b := (1+s.val)/2
  have b₀ : 0≤b := by dsimp only [b]; linarith only [δ₀.trans s.property.1]
  have b₁ : b<1 := by dsimp only [b]; linarith only [s₁]
  have sb : s.val<b := by dsimp only [b]; linarith only [s₁]
  obtain ⟨n₀,late⟩ := eventually_atTop.mp (tReal.eventually ((Iio_mem_nhds sb)))
  obtain ⟨k,kp,lower⟩ :=
    c30rTod2_the_nonnegative_weighted_contact_of_each_actual_native_graph_pays_one_true_pressure_floor_across_all_its_fixed_retained_core_rooms
      D Qe p V Vc src norm b b₀ b₁
  have dif (n : ℕ) (_ : n₀≤n) (i : I) (z : SpaceTimeModel) (Z : z∈V i) :
      DifferentiableAt ℝ (w n i) (actualAxisRepack z).2 := by
    obtain ⟨⟨a,y⟩,⟨_,Y⟩,rfl⟩ := Z
    have roomY := room i y Y
    have v : y∈(A.chart (P (p i))).target := roomY.2.1 ▸ (A.chart (P (p i))).map_source roomY.1
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      (((UC n (P (p i))).contDiffAt ((A.chart (P (p i))).open_target.mem_nhds v)).differentiableAt (by simp))
  have pressure (n : ℕ) (N : n₀≤n) (i : I) (z : SpaceTimeModel) (Z : z∈V i) :
      k≤stationaryGraphPressure (c30rGSharpFromOriginal D Qe (p i) (t n).val) (c30rHeightSlope (w n i)) z := by
    obtain ⟨⟨a,y⟩,⟨a₀,Y⟩,rfl⟩ := Z
    let z := actualAxisRepack.symm (a,y)
    let r := (t n).val
    let G := c30rGSharpFromOriginal D Qe (p i) r
    let x := P ((e i).symm y)
    let h := actualFillingCenteredNativePressure A (F.nativeSharp r) 0 x ((u n)∘(A.chart x).symm)
    have zV : z∈V i := ⟨(a,y),⟨a₀,Y⟩,rfl⟩
    have R : r∈Icc (0:ℝ) b := ⟨δ₀.trans (t n).property.1,(show (t n).val<b from late n N).le⟩
    have hP : 0<h := paid n x (A.chart x x) ((A.chart x).map_source (A.memSource x))
    have xK : x∈P '' K := ⟨(e i).symm y,EQ i y Y,rfl⟩
    have sc : L r x=c30rSourceL D Qe (p i) r z := by
      change c30rTod2OriginalStationaryComparisonL D Qe r (P.symm (P ((e i).symm y)))=_
      rw [P.left_inv (keep (EQ i y Y))]
      exact c30rTod2_the_literal_original_L_on_the_quotient_reads_the_identical_scalar_at_every_true_stationary_time
        D Qe (p i) r a y (Es i Y)
    have hc := contact n x xK
    change 0≤(1+r)^4/4-(1-r^2)*(L r x)^((2:ℝ)/3)/h at hc
    rw [sc] at hc
    have floor : k≤h := lower i z zV r R h hP hc
    have clock := centered n i y Y r (t n).property 0 a
    have q := c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height
      (w n i) 0 z (dif n N i z zV)
    have sym : ((G z)⁻¹).transpose=(G z)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv,c30rPhysicalSharp_symmetric D Qe (p i) r z]
    rw [actualFilling_true_pressure_same_full_conormal_quadratic _ _ _ sym]
    have same : graphActualClockSquare G (c30rTod5TrueComparisonClock (w n i) 0) z=
        -(actualFillingTimeGraphConormal (c30rHeightSlope (w n i) z) ⬝ᵥ
          ((G z)⁻¹*ᵥactualFillingTimeGraphConormal (c30rHeightSlope (w n i) z))) := by
      unfold graphActualClockSquare graphActualClockGradient
      rw [q]
      rfl
    exact floor.trans_eq (clock.symm.trans same)
  obtain ⟨n,_,ε,eP,near,k',kP,all⟩ :=
    c30rTod5_one_late_original_height_is_one_fixed_temporal_clock_for_all_nearby_sharp_core_graphs
      D Qe p V Vc src norm (fun n=>(t n).val) s.val tReal w k kp n₀
      (fun n _=>⟨δ₀.trans (t n).property.1,(t n).property.2⟩) dif pressure
  refine ⟨n,ε,k',eP,near,kP,?_⟩
  intro r R close x xK
  obtain ⟨q,qK,rfl⟩ := xK
  obtain ⟨i,S,Y⟩ := cover q qK
  let y := e i q
  let z := actualAxisRepack.symm ((0:ℝ),y)
  have zV : z∈V i := ⟨(0,y),⟨⟨le_rfl,le_rfl⟩,Y⟩,rfl⟩
  have bound := all r ⟨δ₀.trans R.1,R.2⟩ close i z zV 0 0
  rw [zero_smul,add_zero] at bound
  have read := centered n i y Y r R 0 0
  have q' : (e i).symm y=q := (e i).left_inv S
  rw [q'] at read
  exact bound.trans_eq read

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_late_filling_contacts_produce_a_single_actual_reference_height_with_positive_centered_pressure_on_a_whole_nearby_band

