import C30RTod5OneCommonScaledModelPaysTheActualAngularPhaseAcrossEveryParameterOfTheSameInstalledPhysicalSwitch

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap Metric
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

/-- When the original computation already estimates the active
ADM interpolation, it is its compensated 00 entry, not a separate
estimate for its unblended raw tensor, that determines the timelike
angular travel direction. The same tolerance works on a compact
set of real parameters and material labels before a cut is chosen. -/
theorem c30rTod5_the_true_compensated_time_column_of_the_actually_blended_switch_is_timelike_from_its_own_negative_normalized_00_slot
    {Y:Type*}[TopologicalSpace Y](B:Set Y)(Bc:IsCompact B)
    (N:Y→C30RTod5AnnulusTensor)
    (Ns:ContinuousOn (fun z=>N z 0 0) B)(Nt:∀z∈B,N z 0 0<0):
    ∃ δ>0,∀q∈B,
      ∀ (L:(ℝ×ℝ×ℝ)≃L[ℝ]SpaceModel)
        (a b c:ℝ)(ha:a≠0)(hb:b≠0)(hc:c≠0)(m:ℝ×ℝ)(G:Matrix Ix4 Ix4 ℝ),
      let E:=c30rTod5PhysicalCapTravelFrame L a b c ha hb hc m
      let P:=actualChartJacobian E (0:SpaceTimeModel)
      |(P.transpose*G*P) 0 0-N q 0 0|<δ →
      let v:=actualAxisRepack.symm ((1:ℝ),L (0,-m))
      actualFillingPair4 G v v<0 :=by
  classical
  by_cases Bn:B.Nonempty
  · obtain ⟨z,zB,top⟩:=Bc.exists_isMaxOn Bn Ns
    let δ:= -(N z 0 0)/2
    have δp:0<δ:=div_pos (neg_pos.mpr (Nt z zB)) (by norm_num)
    refine ⟨δ,δp,?_⟩
    intro q qB L a b c ha hb hc m G E P near v
    have q00:(P.transpose*G*P) 0 0<0:=by
      have H : N q 0 0≤N z 0 0:=top qB
      have e: (P.transpose*G*P) 0 0-N q 0 0<δ:=(le_abs_self _).trans_lt near
      dsimp only [δ] at e
      linarith only [e,H,Nt z zB]
    have col:E (eAxis 0)=a • v:=by
      rw [c30rTod5_actual_physical_compensated_frame_reads_the_four_literal_native_columns L a b c ha hb hc m]
      have r0 : (eAxis (0:Ix4)) 0=1:=by simp [eAxis]
      have r1 : (eAxis (0:Ix4)) 1=0:=by simp [eAxis,show (1:Ix4)≠0 by decide]
      have r2 : (eAxis (0:Ix4)) 2=0:=by simp [eAxis,show (2:Ix4)≠0 by decide]
      have r3 : (eAxis (0:Ix4)) 3=0:=by simp [eAxis,show (3:Ix4)≠0 by decide]
      rw [r0,r1,r2,r3,mul_one,mul_zero,show ((0,0):ℝ×ℝ)=0 from rfl,smul_zero,zero_sub]
      have axis : ((a,L (0,-(a • m))):ℝ×SpaceModel)=a • ((1:ℝ),L (0,-m)):=by
        apply Prod.ext
        · change a=a*1
          exact (mul_one _).symm
        · rw [show (a • ((1:ℝ),L ((0:ℝ),-m))).2=a • L ((0:ℝ),-m) from rfl,←map_smul]
          exact congrArg L (Prod.ext (smul_zero _).symm (smul_neg _ _).symm)
      rw [axis,map_smul]
    have bridge := (c30rTod5_the_physical_travel_frame_supplies_invertibility_and_no_spatial_input_in_the_original_time_row
      L a b c ha hb hc m).2.2.2 (eAxis 0) (eAxis 0) G
    change actualFillingPair4 (P.transpose*G*P) (eAxis 0) (eAxis 0)=actualFillingPair4 G (E (eAxis 0)) (E (eAxis 0)) at bridge
    rw [c30rTod5_true_written_pair_on_basis_columns,col] at bridge
    have mul : actualFillingPair4 G (a • v) (a • v)=a^2*actualFillingPair4 G v v:=by
      unfold actualFillingPair4
      simp only [PiLp.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [mul] at bridge
    rw [bridge] at q00
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg (sq_nonneg a) h)) q00
  · exact ⟨1,zero_lt_one,fun q qB=>False.elim (Bn ⟨q,qB⟩)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_compensated_time_column_of_the_actually_blended_switch_is_timelike_from_its_own_negative_normalized_00_slot
