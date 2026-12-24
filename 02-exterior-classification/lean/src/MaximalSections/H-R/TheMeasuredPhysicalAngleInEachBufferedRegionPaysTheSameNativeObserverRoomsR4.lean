import C30RTod5TheSameClosedFillingObserversProduceEveryPhysicalMovingLimitIncludingAtTheEndpointR2
import C30RTod5TheActualFixedComparisonHeightHasOneContinuousPhysicalAngleR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.SwitchedFlux Tod3.SpinWeak
open scoped Topology Manifold ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace SpaceModel B]
  [IsManifold CutModel ∞ B] [CompactSpace B]

/-- Finite maximal graphs are registered once in the same native metric
book. Their compact weighted angle at the chosen center of an orbit
is the *same* moving normal angle in every buffered observation
chart and at the graph's own real stationary height. -/
theorem c30rTod5_the_measured_fixed_comparison_angle_is_the_same_actual_moving_angle_at_every_stationary_height
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (u w : B→ℝ)
    (UC : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (WC : ∀ p,ContDiffOn ℝ 2 (w∘(A.chart p).symm) (A.chart p).target)
    (P : (F.nativeSharp s).pressureAdmissible 0 u)
    (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) (h c : ℝ) :
    let R := (F.nativeSharp s).registerSameHeight 0 u UC P
    let b := (A.chart p).symm y
    let G := (F.nativeSharp s).metricAt 0 p
    let z := actualAxisRepack.symm (h,y)
    let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
    let p₀ := actualGraphVerticalPhysicalSlope (u∘(A.chart p).symm)
    R.writtenFixedComparisonAngle w b (A.chart b b)=
      -chartB G z (stationaryGraphNormalCoord G p₀ z) (graphActualTemporalObserver G θ z) := by
  intro R b G z θ p₀
  let z₀ := actualFillingNativeADMRead p y
  have space₀ : (actualAxisRepack z₀).2=y := by
    change (actualAxisRepack (actualAxisRepack.symm ((0:ℝ),y))).2=y
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have space : (actualAxisRepack z).2=y := by
    change (actualAxisRepack (actualAxisRepack.symm (h,y))).2=y
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have readSpace (p : B) (y : SpaceModel) (_ : y∈(A.chart p).target) :
      (actualAxisRepack (R.read p y)).2=y := by
    change (actualAxisRepack (actualAxisRepack.symm ((0:ℝ),y))).2=y
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have v := (R.fixed_height_pressure_and_angle_are_one_physical_scalar_each w readSpace
    WC b p b ⟨A.memSource b,(A.chart p).map_target Y⟩).2
  have ey : A.chart p b=y := (A.chart p).right_inv Y
  rw [ey] at v
  have sameG : G z=G z₀ := by
    change actualFillingADMShiftMatrix ((F.nativeSharp s).metric p (actualAxisRepack z).2)
      ((F.nativeSharp s).shift p (actualAxisRepack z).2) 0=
      actualFillingADMShiftMatrix ((F.nativeSharp s).metric p (actualAxisRepack z₀).2)
      ((F.nativeSharp s).shift p (actualAxisRepack z₀).2) 0
    rw [space,space₀]
  have M : G z=F.G s p y := sameG.trans (F.nativeSharpReadsAllOriginalMetricSlots s 0 p y)
  have sym : (G z).transpose=G z := by rw [M]; exact F.symmetric s p y Y
  have det : IsUnit (G z).det := by
    rw [M]
    exact isUnit_iff_ne_zero.mpr (F.negative s p y Y).ne
  have d : DifferentiableAt ℝ (w∘(A.chart p).symm) (actualAxisRepack z).2 := by
    rw [space]
    exact ((WC p).contDiffAt ((A.chart p).open_target.mem_nhds Y)).differentiableAt (by norm_num)
  have s₀ (k : Ix3) : R.slope p z₀ k= p₀ z k := by
    change actualFillingNativeGraphSlope A u p z₀ k=p₀ z k
    unfold actualFillingNativeGraphSlope
    change fderiv ℝ (u∘(A.chart p).symm) (actualAxisRepack z₀).2 (endUnitAxis k)=p₀ z k
    rw [space₀]
    change _= (actualGraphFullJetDisplay (u∘(A.chart p).symm) (actualAxisRepack z).2).2.2 k
    rw [space,actualGraph_same_regraph_actual_slope_in_Appendix_axis]
  have u₀ : R.slope p z₀=p₀ z := funext s₀
  have w₀ : actualFillingNativeGraphSlope A w p z₀=
      (fun i=>chartDirectional (endUnitAxis i) (w∘(A.chart p).symm) (actualAxisRepack z).2) := by
    funext i
    unfold actualFillingNativeGraphSlope chartDirectional
    rw [space₀,space]
  have pressure : R.writtenPressure p y=stationaryGraphPressure G p₀ z := by
    change stationaryGraphPressure G (R.slope p) z₀=stationaryGraphPressure G p₀ z
    unfold stationaryGraphPressure
    rw [sameG,u₀]
  rw [v]
  unfold ActualFillingC2RegisteredGraphData.writtenFixedComparisonAngle
  change c30rTod5WrittenComparisonAngle (G z₀) (actualFillingTimeGraphConormal (R.slope p z₀))
    (actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A w p z₀)) (R.writtenPressure p y)=_
  rw [←sameG,u₀,w₀,pressure]
  exact c30rTod5_written_comparison_angle_is_the_exact_same_original_normal_pairing
    G p₀ (w∘(A.chart p).symm) c z sym det d

/-- To use one of the compact comparison estimates at an actual orbit,
take a whole open room within its buffer. This applies to a core
clock, a mirrored core clock, a true inner or outer comparison
annulus, or the temporal clock on each joined band. No weight or
normal is silently reset when the designated spatial chart changes. -/
theorem c30rTod5_the_fixed_angle_of_one_actual_buffered_region_gives_its_own_native_compact_observation
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (t : ℕ→ℝ) (u : ℕ→B→ᵇℝ) (w : B→ℝ)
    (UC : ∀ n p,ContDiffOn ℝ 2 (u n∘(A.chart p).symm) (A.chart p).target)
    (WC : ∀ p,ContDiffOn ℝ ∞ (w∘(A.chart p).symm) (A.chart p).target)
    (P : ∀ n,(F.nativeSharp (t n)).pressureAdmissible 0 (u n))
    (O : Set B) (Oo : IsOpen O) (N : ℕ) (M : ℝ) (Mp : 0≤M)
    (price : ∀ n≥N,∀ b∈O,let R := (F.nativeSharp (t n)).registerSameHeight 0 (u n) (UC n) (P n)
      R.writtenFixedComparisonAngle w b (A.chart b b)∈Icc 1 M)
    (p : B) (x : SpaceModel) (X : x∈(A.chart p).target) (Y : (A.chart p).symm x∈O)
    (c : ℝ) (v : SpaceModel)
    (time : let G := (F.nativeSharp s).metricAt 0 p
      let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
      let z := actualAxisRepack.symm (0,x)
      let W := actualAxisRepack.symm ((1:ℝ),v)
      0<graphActualClockSquare G θ z ∧ chartB G z W W<0 ∧ 0<fderiv ℝ θ z W) :
    Nonempty (C30RTod5ObservedPhysicalComparisonChart A F s t u p x) := by
  let V := (A.chart p).target ∩ (A.chart p).symm ⁻¹' O
  have Vo : IsOpen V :=
    (A.chart p).continuousOn_symm.isOpen_inter_preimage (A.chart p).open_target Oo
  refine ⟨{ V := V
            Vo := Vo
            xV := ⟨X,Y⟩
            VT := inter_subset_left
            w := w∘(A.chart p).symm
            wc := (WC p).mono inter_subset_left
            c := c
            v := v
            Bprice := M
            Bpos := Mp
            N := N
            pressure := time.1
            timelike := time.2.1
            timeSign := time.2.2
            angle := ?_ }⟩
  intro n h y B
  let b := (A.chart p).symm y
  let R := (F.nativeSharp (t n)).registerSameHeight 0 (u n) (UC n) (P n)
  let G := (F.nativeSharp (t n)).metricAt 0 p
  let wₙ := u n∘(A.chart p).symm
  let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
  let z := actualGraphTiltedRepackImmersion wₙ y
  let a := -chartB G z (stationaryGraphNormalCoord G (actualGraphVerticalPhysicalSlope wₙ) z)
    (graphActualTemporalObserver G θ z)
  have A₀ : R.writtenFixedComparisonAngle w b (A.chart b b)∈Icc 1 M := price n h b B.2
  have E : R.writtenFixedComparisonAngle w b (A.chart b b)=a :=
    c30rTod5_the_measured_fixed_comparison_angle_is_the_same_actual_moving_angle_at_every_stationary_height
      A F (t n) (u n) w (UC n) (fun q=>(WC q).of_le (by simp)) (P n) p y B.1 (u n b) c
  have same : a∈Icc 1 M := E ▸ A₀
  exact ⟨zero_lt_one.trans_le same.1,same.2⟩

#print axioms c30rTod5_the_measured_fixed_comparison_angle_is_the_same_actual_moving_angle_at_every_stationary_height
#print axioms c30rTod5_the_fixed_angle_of_one_actual_buffered_region_gives_its_own_native_compact_observation
end
end EMClassification.Tod4
