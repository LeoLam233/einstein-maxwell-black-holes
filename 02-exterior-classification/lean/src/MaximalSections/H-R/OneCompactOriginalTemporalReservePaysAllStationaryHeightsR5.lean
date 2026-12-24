import C30RTod5ActualCompactClockReserveR2
import C30RLead14WeightedReservePoint

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B]

set_option maxHeartbeats 900000 in
/-- The ACTUAL temporal observer of the old ADM shift continuation,
and its matrix and inverse bounds, are uniform on any compact base
patch for every stationary height. The observer is part of the same
physical metric. In particular the zero-height test does not replace
or assume the time derivatives of an arbitrary metric. -/
theorem c30rTod5_a_single_compact_native_temporal_reserve_pays_the_actual_old_observer_at_all_stationary_heights
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (Lor : ∀ t p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
      ∀ a b,actualFillingPair4 (D.metricAt t p (actualFillingNativeADMRead p y)) a b=
        graphMinkowskiPair (J a) (J b))
    (Tem : ∀ t p y,y∈(A.chart p).target→((D.metricAt t p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
    (p : B) (T : Set ℝ) (K : Set SpaceModel) (Tc : IsCompact T) (Kc : IsCompact K)
    (KV : K⊆(A.chart p).target) :
    ∃ a b C : ℝ,0≤a∧0≤b∧0≤C ∧ ∀ t∈T,∀ y∈K,∀ h : ℝ,
      let z := actualAxisRepack.symm (h,y)
      let G := D.metricAt t p
      (∀ i j,|G z i j|≤a) ∧
      (∀ i j,|(G z)⁻¹ i j|≤b) ∧
      actualGraphWrittenCoordinateBound C (graphActualTemporalObserver G (axisRead 0) z) := by
  let R := C30RLead14ActualStationaryChartRoom A p
  let G := fun t=>D.metricAt t p
  let E := T×ˢ(actualFillingNativeADMRead p '' K)
  have aC : Continuous (actualFillingNativeADMRead p) :=
    actualAxisRepack.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have Ec : IsCompact E := Tc.prod (Kc.image aC)
  have rr (y : SpaceModel) : (actualAxisRepack (actualFillingNativeADMRead p y)).2=y := by
    simp only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have ER : E⊆R := by
    intro z Z
    obtain ⟨y,Y,h⟩ := Z.2
    change (actualAxisRepack z.2).2∈(A.chart p).target
    rw [←h,rr]
    exact KV Y
  obtain ⟨Ro,cS,gD,gSym,gLor⟩ := c30rLead14_entire_same_real_ADM_family_has_its_joint_physical_rooms A D Lor p
  have gI (z : ℝ×SpaceTimeModel) (Z : z∈R) : IsUnit (G z.1 z.2).det :=
    isUnit_iff_ne_zero.mpr (gD z Z).ne
  have st (t : ℝ) (z : SpaceTimeModel) : G t z=G t (actualFillingNativeADMRead p (actualAxisRepack z).2) := by
    simp only [G,ActualFillingNativeADMAtlas.metricAt,actualFillingNativeADMRead,
      ContinuousLinearEquiv.apply_symm_apply]
  have tempo (q : ℝ×SpaceTimeModel) (Q : q∈R) : ((G q.1 q.2)⁻¹) 0 0<0 := by
    rw [st q.1 q.2]
    exact Tem q.1 p _ Q
  obtain ⟨a,b,L,a0,b0,L0,price⟩ :=
    c30rTod5_the_genuine_buffered_joint_temporal_metric_pays_the_full_old_angle_reserve G R E Ro Ec ER cS gI tempo
  let C := L^(-(1/2):ℝ)*(4*b)
  have C0 : 0≤C := mul_nonneg (Real.rpow_nonneg L0.le _) (by positivity)
  refine ⟨a,b,C,a0,b0,C0,?_⟩
  intro t Tt y Y h z G'
  let z₀ := actualFillingNativeADMRead p y
  have ZE : (t,z₀)∈E := ⟨Tt,⟨y,Y,rfl⟩⟩
  have P := price (t,z₀) ZE
  let q := graphActualClockSquare G' (axisRead 0) z₀
  have hq : L≤q := P.hL
  have qp : 0<q := L0.trans_le hq
  have pp : q^(-(1/2):ℝ)≤L^(-(1/2):ℝ) := by
    rw [Real.rpow_neg qp.le,Real.rpow_neg L0.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos qp _) (Real.rpow_pos_of_pos L0 _)).2
      (Real.rpow_le_rpow L0.le hq (by norm_num))
  have grad (i : Ix4) : |graphActualClockGradient G' (axisRead 0) z₀ i|≤4*b := by
    let I := (G' z₀)⁻¹
    let c := graphActualClockCovector (axisRead 0) z₀
    change |∑ j : Ix4,I i j*c j|≤4*b
    calc
      _ ≤ ∑ j : Ix4,|I i j*c j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Ix4,b := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul,←mul_one b]
        exact mul_le_mul (P.invVal i j) (P.clockVal j) (abs_nonneg (c j)) b0
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have PV : actualGraphWrittenCoordinateBound C (graphActualTemporalObserver G' (axisRead 0) z₀) := by
    intro i
    change |(-q^(-(1/2):ℝ))*graphActualClockGradient G' (axisRead 0) z₀ i|≤C
    rw [abs_mul,abs_neg,abs_of_nonneg (Real.rpow_nonneg qp.le _)]
    exact mul_le_mul pp (grad i) (abs_nonneg _) (Real.rpow_nonneg L0.le _)
  have atY : (actualAxisRepack z).2=y := by
    simp only [z,ContinuousLinearEquiv.apply_symm_apply]
  have E₀ : G' z=G' z₀ := by
    change G t z=G t z₀
    rw [st t z,atY]
  have V₀ : graphActualTemporalObserver G' (axisRead 0) z=
      graphActualTemporalObserver G' (axisRead 0) z₀ := by
    have cg (v : SpaceTimeModel) : graphActualClockCovector (axisRead 0) v=
        (fun i : Ix4=>(axisRead (0 : Ix4)) (eAxis i)) := by
      funext i
      change (fderiv ℝ (fun w : SpaceTimeModel=>(axisRead (0 : Ix4)) w) v) (eAxis i)=_
      rw [(axisRead (0 : Ix4)).fderiv]
    unfold graphActualTemporalObserver graphActualClockSquare graphActualClockGradient
    simp only [cg,E₀]
  exact ⟨E₀.symm ▸ P.gVal,E₀.symm ▸ P.invVal,V₀.symm ▸ PV⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_a_single_compact_native_temporal_reserve_pays_the_actual_old_observer_at_all_stationary_heights
