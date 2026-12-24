import C30RSeatSpin.OriginalPhysicalOneClosedParameterChartPaysTheSameFilledWeightedAnglesWithoutAssumingAnOpenErnstFamilyR2
import C30RTod5ThePhysicalPathsAndMeasuredAnglesPayTheActualCompactContinuationLimit

/-! At every point in the interior of the real joined band, the
same filled family supplies the exact observer room used by the
compact-limit theorem. Only the same graph's actual rim angle and
height bound enter the estimate. No new reference section is
selected in this band: its clock is the physical product time. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

private theorem same_zero_reference_clock_has_actual_time_derivative
    (c : ℝ) (z : SpaceTimeModel) :
    fderiv ℝ (c30rTod5TrueComparisonClock (fun _ : SpaceModel=>0) c) z=axisRead 0 := by
  have H : (c30rTod5TrueComparisonClock (fun _ : SpaceModel=>0) c)=(fun z=>axisRead 0 z+c) := by
    funext y
    change axisRead 0 y-0+c=axisRead 0 y+c
    rw [sub_zero]
  rw [H,((axisRead 0).hasFDerivAt.add_const c).fderiv]

private theorem same_zero_reference_clock_has_actual_time_square
    (G : Cov2) (c : ℝ) (z : SpaceTimeModel) :
    graphActualClockSquare G (c30rTod5TrueComparisonClock (fun _ : SpaceModel=>0) c) z= -((G z)⁻¹) 0 0 := by
  have C : graphActualClockCovector (c30rTod5TrueComparisonClock (fun _ : SpaceModel=>0) c) z=
      graphActualClockCovector (axisRead 0) z := by
    unfold graphActualClockCovector chartPartial
    rw [same_zero_reference_clock_has_actual_time_derivative c z,ContinuousLinearMap.fderiv]
  have Q : graphActualClockSquare G (c30rTod5TrueComparisonClock (fun _ : SpaceModel=>0) c) z=
      graphActualClockSquare G (axisRead 0) z := by
    unfold graphActualClockSquare graphActualClockGradient
    rw [C]
  exact Q.trans (c30rLead14_written_time_axis_square_is_the_true_inverse_slot G z)

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] [SecondCountableTopology B]
  [CompactSpace B] [PreconnectedSpace B] [IsManifold CutModel ∞ B]

/-- The fixed closed join/cap block has its genuine `dt` estimate
throughout [δ,1] (including at the last continuation parameter).
An actual moving graph gives its own native observer room there. -/
theorem c30rTod2_the_same_closed_actual_join_keeps_its_native_temporal_angle_on_all_its_real_faces_and_in_the_interior
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (δ : ℝ) (δ₀ : 0<δ) (δ₁ : δ<1)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (joint : ∀ p a b,ContDiffOn ℝ ∞ (fun z : ℝ×SpaceModel=>F.G z.1 p z.2 a b)
      (Icc δ (1:ℝ)×ˢ(A.chart p).target))
    (C : ∀ r∈Icc δ (1:ℝ),C30RTod5PhysicalFutureAffineColumn A F r)
    (Lor : ∀ r∈Icc δ (1:ℝ),∀ p y,y∈(A.chart p).target→
      ∃ I : SpaceTimeModel≃L[ℝ]SpaceTimeModel,∀ a b,
        actualFillingPair4 (F.G r p y) a b=graphMinkowskiPair (I a) (I b))
    (initial : ∀ r (R : r∈Icc δ (1:ℝ)),∃ p : B,
      let y := A.chart p p
      let G := (F.nativeSharp r).metricAt 0 p
      let z := actualFillingNativeADMRead p y
      let W := actualAxisRepack.symm ((1:ℝ),(C r R).v p y)
      chartB G z (eAxis 0) (eAxis 0)<0 ∧ chartB G z W (eAxis 0)<0)
    (s : Icc δ (1:ℝ)) (t : ℕ→Icc δ (1:ℝ)) (ts : Tendsto t atTop (𝓝 s))
    (x₀ : B) (u : ℕ→B→ᵇℝ)
    (U : ∀ n,C30RTod5ActualNormalizedSharpZero F x₀ (t n).val (u n))
    (K : Set B) (Kc : IsCompact K) (V : Set B) (Vo : IsOpen V) (KV : K⊆V)
    (time : ∀ r∈Icc δ (1:ℝ),∀ p y,
      y∈(A.chart p).target→(A.chart p).symm y∈V→((F.G r p y)⁻¹) 0 0<0)
    (H rim : ℝ) (H₀ : 0≤H) (rim₁ : 1≤rim) (n₀ : ℕ)
    (height : ∀ n≥n₀,∀ x∈K,u n x∈Icc (-H) H)
    (boundary : ∀ n≥n₀,∀ x∈K\interior K,
      let uc := fun p=>(contMDiffOn_iff_contDiffOn.mp ((U n).1.comp_contMDiffOn (he p))).of_le
        (show (2:ℕ∞ω)≤∞ by simp)
      let R := (F.nativeSharp (t n).val).registerSameHeight 0 (u n) uc (U n).2.2.1
      R.writtenFixedComparisonAngle (fun _=>0) x (A.chart x x)≤rim) :
    (∃ N : ℕ,∃ M : ℝ,1≤M ∧ ∀ n≥N,∀ x∈K,
      let uc := fun p=>(contMDiffOn_iff_contDiffOn.mp ((U n).1.comp_contMDiffOn (he p))).of_le
        (show (2:ℕ∞ω)≤∞ by simp)
      let R := (F.nativeSharp (t n).val).registerSameHeight 0 (u n) uc (U n).2.2.1
      R.writtenFixedComparisonAngle (fun _=>0) x (A.chart x x)∈Icc 1 M) ∧
    (∀ p y,y∈(A.chart p).target→(A.chart p).symm y∈interior K→
      Nonempty (C30RTod5ObservedPhysicalComparisonChart A F s.val (fun n=>(t n).val) u p y)) := by
  let w : B→ℝ := fun _=>0
  let k : ℝ := 1+(H-(-H))
  have Wc (p : B) : ContDiffOn ℝ ∞ (w∘(A.chart p).symm) (A.chart p).target := contDiffOn_const
  have UC (n : ℕ) (p : B) : ContDiffOn ℝ ∞ (u n∘(A.chart p).symm) (A.chart p).target :=
    contMDiffOn_iff_contDiffOn.mp ((U n).1.comp_contMDiffOn (he p))
  let PP (n : ℕ) : (F.nativeSharp (t n).val).pressureAdmissible 0 (u n) := (U n).2.2.1
  have Gread (r : ℝ) (p : B) (z : SpaceTimeModel) :
      (F.nativeSharp r).metricAt 0 p z=F.G r p (actualAxisRepack z).2 := by
    let y := (actualAxisRepack z).2
    have h : (F.nativeSharp r).metricAt 0 p z=
        (F.nativeSharp r).metricAt 0 p (actualFillingNativeADMRead p y) := by
      simp only [y,ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    exact h.trans (F.nativeSharpReadsAllOriginalMetricSlots r 0 p y)
  have square (r : ℝ) (R : r∈Icc δ (1:ℝ)) (p : B) (z : SpaceTimeModel)
      (Y : (actualAxisRepack z).2∈(A.chart p).target)
      (W : (A.chart p).symm (actualAxisRepack z).2∈V) :
      0<graphActualClockSquare ((F.nativeSharp r).metricAt 0 p)
        (c30rTod5TrueComparisonClock (w∘(A.chart p).symm) k) z := by
    change 0<graphActualClockSquare ((F.nativeSharp r).metricAt 0 p)
      (c30rTod5TrueComparisonClock (fun _ : SpaceModel=>0) k) z
    rw [same_zero_reference_clock_has_actual_time_square,Gread]
    exact neg_pos.mpr (time r R p _ Y W)
  have hand (p : B) (z : SpaceTimeModel) (v : SpaceModel) :
      0<fderiv ℝ (c30rTod5TrueComparisonClock (w∘(A.chart p).symm) k) z (actualAxisRepack.symm ((1:ℝ),v)) := by
    change 0<fderiv ℝ (c30rTod5TrueComparisonClock (fun _ : SpaceModel=>0) k) z
      (actualAxisRepack.symm ((1:ℝ),v))
    rw [same_zero_reference_clock_has_actual_time_derivative]
    change (0:ℝ)<(actualAxisRepack (actualAxisRepack.symm ((1:ℝ),v))).1
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact zero_lt_one
  obtain ⟨N,M,M₁,angles⟩ :=
    c30rTod2_the_closed_positive_sharp_band_pays_the_actual_fixed_weighted_angle_on_the_same_filled_graphs_even_at_its_endpoint
      A F δ δ₀ δ₁ joint C Lor initial s t ts u UC PP (fun n=>(U n).2.2.2)
      K Kc V Vo KV w continuous_const Wc (-H) H rim ((neg_nonpos.mpr H₀).trans H₀) rim₁
      (fun _ _=>⟨neg_nonpos.mpr H₀,H₀⟩) 1 zero_lt_one
      (fun r R _ p z Y x=>square r R p z Y x)
      (fun r R _ p y _ _=>hand p (actualAxisRepack.symm (-H,y)) ((C r R).v p y)) n₀ height boundary
  refine ⟨⟨N,M,M₁,angles⟩,?_⟩
  intro p y Y X
  have bound : ∀ n≥N,∀ x∈interior K,
      let R := (F.nativeSharp (t n).val).registerSameHeight 0 (u n) (fun p=>(UC n p).of_le (by simp)) (PP n)
      R.writtenFixedComparisonAngle w x (A.chart x x)∈Icc 1 M :=
    fun n hn x hx=>angles n hn x (interior_subset hx)
  let v := (C s.val s.property).v p y
  let z := actualAxisRepack.symm ((0:ℝ),y)
  have y0 : (actualAxisRepack z).2=y := by simp only [z,ContinuousLinearEquiv.apply_symm_apply]
  have square₀ := square s.val s.property p z (y0.symm ▸ Y)
    (y0.symm ▸ KV (interior_subset X))
  have tilt : chartB ((F.nativeSharp s.val).metricAt 0 p) z
      (actualAxisRepack.symm ((1:ℝ),v)) (actualAxisRepack.symm ((1:ℝ),v))<0 :=
    (C s.val s.property).actualTimelike p y Y
  exact c30rTod5_the_fixed_angle_of_one_actual_buffered_region_gives_its_own_native_compact_observation
    A F s.val (fun n=>(t n).val) u w (fun n p=>(UC n p).of_le (by simp))
    (fun p=>(Wc p).of_le (by simp)) PP (interior K) isOpen_interior N M
    (zero_le_one.trans M₁) bound p y Y X k v ⟨square₀,tilt,hand p z v⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_closed_actual_join_keeps_its_native_temporal_angle_on_all_its_real_faces_and_in_the_interior

