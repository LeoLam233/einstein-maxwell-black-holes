import C30RTod5TheMeasuredPhysicalAngleInEachBufferedRegionPaysTheSameNativeObserverRoomsR4
import C30RTod5TheActualTwoWaySharpFillingPathsPayTheSameNormalizedGraphHeightWithoutOldTemporalityR3
import C30RTod5TheTrueRawRankFamilyCarriesBothTheOldTimeOneNormalAndTheOldPathConeR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [CompactSpace B] [PreconnectedSpace B]

/-- One actual compact filling pays the moving-limit input of the
positive-parameter continuation from its own two-way timed paths
and its measured local comparison angles. The upper/lower heights
are calculated from the SAME paths, not separately assumed; the
initial future sign comes from the unchanged zero-shift outer cap,
where its real temporal observer is the time-one original normal.
The local comparison records are assembled in the actual charts,
including at a closed endpoint of the positive parameter interval. -/
theorem c30rTod5_the_same_true_filling_paths_and_measured_comparison_angles_pay_its_whole_compact_parameter_limit
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (δ : ℝ) (δ₀ : 0<δ) (δ₁ : δ<1)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (joint : ∀ p i j,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 i j)
      (Icc δ (1:ℝ)×ˢ(A.chart p).target))
    (Lor : ∀ r∈Icc δ (1:ℝ),∀ p y,y∈(A.chart p).target→
      ∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ u v,actualFillingPair4 (F.G r p y) u v=graphMinkowskiPair (J u) (J v))
    (s : Icc δ (1:ℝ)) (t : ℕ→Icc δ (1:ℝ)) (ts : Tendsto t atTop (𝓝 s))
    (u : ℕ→B→ᵇℝ) (x₀ : B)
    (U : ∀ n,C30RTod5ActualNormalizedSharpZero F x₀ (t n).val (u n))
    (a b : ℝ) (C : ∀ n,C30RTod5PhysicalFutureAffineColumn A F (t n).val)
    (path : ∀ n x,
      C30RTod5TrueSharpFilledTimelikeChain A F (t n).val (C n) (a,x₀) (0,x) ∧
      C30RTod5TrueSharpFilledTimelikeChain A F (t n).val (C n) (0,x) (b,x₀))
    (outer : ∀ n,∃ p : B,
      let y := A.chart p p
      let G := F.G (t n).val p y
      (C n).v p y=c30rTod5ActualUnitTimeSpatialColumn G ∧ (G⁻¹) 0 0<0 ∧ G 0 0<0)
    (angleRooms : ∀ p y,y∈(A.chart p).target→
      ∃ (w : B→ℝ) (O : Set B) (c : ℝ) (v : SpaceModel) (N : ℕ) (M : ℝ),
        (∀ j,ContDiffOn ℝ ∞ (w∘(A.chart j).symm) (A.chart j).target) ∧
        IsOpen O ∧ (A.chart p).symm y∈O ∧ 0≤M ∧
        (∀ n≥N,∀ x∈O,
          let uc := fun j=>(contMDiffOn_iff_contDiffOn.mp ((U n).1.comp_contMDiffOn (he j))).of_le
            (show (2:ℕ∞ω)≤∞ by simp)
          let R := (F.nativeSharp (t n).val).registerSameHeight 0 (u n) uc (U n).2.2.1
          R.writtenFixedComparisonAngle w x (A.chart x x)∈Icc 1 M) ∧
        (let G := (F.nativeSharp s.val).metricAt 0 p
         let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
         let z := actualAxisRepack.symm (0,y)
         let W := actualAxisRepack.symm ((1:ℝ),v)
         0<graphActualClockSquare G θ z ∧ chartB G z W W<0 ∧ 0<fderiv ℝ θ z W)) :
    ∃ (w : B→ᵇℝ) (d : ℕ→ℕ),StrictMono d ∧ Tendsto (u∘d) atTop (𝓝 w) ∧
      ∀ p y,y∈(A.chart p).target→
        Nonempty (C30RTod5FilledSharpPhysicalLimitJetGerm A (F.nativeSharp s.val) (u∘d) p y) := by
  have sm (n : ℕ) (p : B) : ContDiffOn ℝ ∞ (u n∘(A.chart p).symm) (A.chart p).target :=
    contMDiffOn_iff_contDiffOn.mp ((U n).1.comp_contMDiffOn (he p))
  have UC (n : ℕ) (p : B) : ContDiffOn ℝ 2 (u n∘(A.chart p).symm) (A.chart p).target :=
    (sm n p).of_le (by simp)
  have P (n : ℕ) : (F.nativeSharp (t n).val).pressureAdmissible 0 (u n) := (U n).2.2.1
  have initial (n : ℕ) : ∃ p : B,
      let y := A.chart p p
      let G := (F.nativeSharp (t n).val).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1:ℝ),(C n).v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0 := by
    obtain ⟨p,Cread,clock,K0⟩ := outer n
    let y := A.chart p p
    let G := (F.nativeSharp (t n).val).metricAt 0 p
    let z := actualFillingNativeADMRead p y
    let W := actualAxisRepack.symm ((1:ℝ),(C n).v p y)
    have Ry : y∈(A.chart p).target := (A.chart p).map_source (A.memSource p)
    have GM : G z=F.G (t n).val p y := F.nativeSharpReadsAllOriginalMetricSlots (t n).val 0 p y
    have GN : IsUnit (G z).det := by rw [GM]; exact isUnit_iff_ne_zero.mpr (F.negative (t n).val p y Ry).ne
    have S : (G z).transpose=G z := by rw [GM]; exact F.symmetric (t n).val p y Ry
    have T : ((G z)⁻¹) 0 0<0 := by rw [GM]; exact clock
    have W0 : W=actualAxisRepack.symm ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn (G z)) := by
      change actualAxisRepack.symm ((1:ℝ),(C n).v p y)=_
      rw [Cread,GM]
    have square : chartB G z (eAxis 0) (eAxis 0)=G z 0 0 := by
      rw [chartB_eval]
      simp [eAxis]
    have symm : chartB G z W (eAxis 0)=chartB G z (eAxis 0) W :=
      c30rLead14_written_symm_of_same_matrix G z W (eAxis 0)
        (fun i j=>(congrArg (fun H : Matrix Ix4 Ix4 ℝ=>H i j) S).symm)
    have pair := c30rTod5_actual_unit_time_column_pairs_as_the_original_clock_not_as_the_Killing_vector
      G z GN T.ne (eAxis 0)
    change chartB G z (eAxis 0)
      (actualAxisRepack.symm ((1:ℝ),c30rTod5ActualUnitTimeSpatialColumn (G z)))=
      (eAxis 0) 0 / ((G z)⁻¹) 0 0 at pair
    refine ⟨p,?_,?_⟩
    · change chartB G z (eAxis 0) (eAxis 0)<0
      rw [square,GM]
      exact K0
    · change chartB G z W (eAxis 0)<0
      rw [symm,W0,pair]
      exact div_neg_of_pos_of_neg (show 0<(eAxis 0) 0 by simp [eAxis]) T
  have H (n : ℕ) (x : B) : u n x∈Icc (-b) (-a) :=
    c30rTod5_the_same_two_way_future_sharp_filling_paths_bound_every_normalized_maximal_height
      A F (t n).val (C n) (u n) (u n).continuous (UC n) (P n) (Lor _ (t n).property)
      (initial n) x₀ (U n).2.1 a b (path n) x
  have rooms (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      Nonempty (C30RTod5ObservedPhysicalComparisonChart A F s.val (fun n=>(t n).val) u p y) := by
    obtain ⟨w,O,c,v,N,M,WC,Oo,YO,Mp,price,C0⟩ := angleRooms p y Y
    exact c30rTod5_the_fixed_angle_of_one_actual_buffered_region_gives_its_own_native_compact_observation
      A F s.val (fun n=>(t n).val) u w UC WC P O Oo N M Mp price p y Y YO c v C0
  exact c30rTod5_every_filled_physical_limit_at_a_closed_parameter_is_returned_by_its_true_compact_comparison_charts
    A F δ δ₀ δ₁ he joint Lor s t ts u x₀ U (-b) (-a) H rooms

#print axioms c30rTod5_the_same_true_filling_paths_and_measured_comparison_angles_pay_its_whole_compact_parameter_limit
end
end EMClassification.Tod4
