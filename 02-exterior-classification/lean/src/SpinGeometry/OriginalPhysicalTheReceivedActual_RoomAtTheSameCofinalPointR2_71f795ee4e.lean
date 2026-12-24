import C30RSeatSpin.OriginalPhysicalTheSameCofinalFillingChartsPayOneWeightedAngleAcrossTheOriginalCompactCoreR2

/-! Once the same fixed comparison height has its strict pressure
at a true retained graph point, the room used by the weighted
maximum is obtained from the actual written pressure itself. No
all-chart temporal barrel of the varying filled metrics is assumed. -/

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SwitchedFlux
open scoped Topology ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

/-- The actual pressure price is taken at the height of the same
already solved graph. Its scalar is continuous and independent of
stationary height, so it opens the exact local clock room required
by the cofinal weighted maximum without choosing a larger atlas. -/
theorem c30rTod2_the_received_positive_pressure_reserve_and_signed_clock_open_their_own_actual_cofinal_weight_room
    {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B] [PreconnectedSpace B] [Nonempty B]
    [ChartedSpace SpaceModel B] [IsManifold CutModel ∞ B]
    (A : ActualSpatialMetricAtlas B) (F : C30RTod5ActualSameFillingSharpFamily A)
    (s : ℝ) (T : C30RTod5PhysicalFutureAffineColumn A F s) (u w : B→ℝ)
    (UC : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (WC : ∀ p,ContDiffOn ℝ 2 (w∘(A.chart p).symm) (A.chart p).target)
    (P : (F.nativeSharp s).pressureAdmissible 0 u)
    (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target)
    (c a b C L : ℝ) :
    let G := (F.nativeSharp s).metricAt 0 p
    let θ := c30rTod5TrueComparisonClock (w∘(A.chart p).symm) c
    let z₀ := actualFillingNativeADMRead p y
    let h := u∘(A.chart p).symm
    0<fderiv ℝ θ z₀ (actualAxisRepack.symm (1,T.v p y)) →
    C30RLead14OriginalWeightedReserve G θ (actualGraphTiltedRepackImmersion h y) a b C L →
    C30RTod2SameActualCofinalWeightedReceivingRoom A F s T u w c a b C L ((A.chart p).symm y) := by
  intro G θ z₀ h hand reserve
  let R := (F.nativeSharp s).registerSameHeight 0 u UC P
  let q := fun k=>R.writtenFixedComparisonPressure w k (A.chart k k)
  let E := A.chart p
  have sp (p : B) (y : SpaceModel) (_ : y∈(A.chart p).target) :
      (actualAxisRepack (R.read p y)).2=y := by
    change (actualAxisRepack (actualFillingNativeADMRead p y)).2=y
    simp only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have sy (k : B) (r : SpaceModel) (Z : r∈(A.chart k).target) :
      (R.G k (R.read k r)).transpose=R.G k (R.read k r) := by
    change (((F.nativeSharp s).metricAt 0 k (actualFillingNativeADMRead k r))).transpose=
      (F.nativeSharp s).metricAt 0 k (actualFillingNativeADMRead k r)
    rw [F.nativeSharpReadsAllOriginalMetricSlots]
    exact F.symmetric s k r Z
  obtain ⟨qc,_,read⟩ := R.the_same_fixed_height_owns_one_continuous_physical_angle_on_the_retained_piece w sp WC sy
  have same (z : SpaceTimeModel) (Z : (actualAxisRepack z).2∈E.target) :
      q (E.symm (actualAxisRepack z).2)=graphActualClockSquare G θ z := by
    let r := (actualAxisRepack z).2
    let z' := actualFillingNativeADMRead p r
    have zp : (actualAxisRepack z').2=r := by
      simp only [z',actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
    have qz := (read p r Z c).1
    change q (E.symm r)=graphActualClockSquare G θ z' at qz
    have g : G z'=G z := by
      simp only [G,ActualFillingNativeADMAtlas.metricAt,zp,r]
    have D : DifferentiableAt ℝ (w∘(A.chart p).symm) r :=
      ((WC p).contDiffAt (E.open_target.mem_nhds Z)).differentiableAt (by norm_num)
    have c0 := c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height
      (w∘(A.chart p).symm) c z D
    have c1 := c30rTod5_true_comparison_clock_has_the_conormal_of_its_own_fixed_height
      (w∘(A.chart p).symm) c z' (zp.symm ▸ D)
    rw [zp] at c1
    have con : graphActualClockCovector θ z'=graphActualClockCovector θ z :=
      c1.trans c0.symm
    have sq : graphActualClockSquare G θ z'=graphActualClockSquare G θ z := by
      unfold graphActualClockSquare graphActualClockGradient
      rw [con,g]
    exact qz.trans sq
  let O := E.target∩(q∘E.symm) ⁻¹' Ioi 0
  have Oo : IsOpen O := (qc.comp_continuousOn E.continuousOn_symm).isOpen_inter_preimage E.open_target isOpen_Ioi
  let j := actualGraphTiltedRepackImmersion h
  have hy : (actualAxisRepack (j y)).2=y := by
    change (actualAxisRepack (actualAxisRepack.symm (h y,y))).2=y
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have p0 : 0<q (E.symm y) := by
    have E₀ := same (j y) (by rwa [hy])
    rw [hy] at E₀
    rw [E₀]
    exact reserve.L0.trans_le reserve.hL
  refine ⟨p,y,O,Oo,⟨Y,p0⟩,inter_subset_left,rfl,?_,hand,reserve⟩
  intro z Z
  rw [←same z Z.1]
  exact Z.2

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod2_the_received_positive_pressure_reserve_and_signed_clock_open_their_own_actual_cofinal_weight_room
