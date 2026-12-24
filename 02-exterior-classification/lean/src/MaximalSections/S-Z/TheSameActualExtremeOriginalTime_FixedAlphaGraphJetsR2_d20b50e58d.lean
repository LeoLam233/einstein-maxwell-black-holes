import C30RTod5TheTrueCentralAffineTimeObserverConvertsItsActualAngleToBothNativeSlopeAndPressurePricesR2
import C30RTod5AtEachTruePositiveOldJetTheOriginalNonstationaryCurrentAndHeightSourceKeepTheExactMeasuredOperatorPricesOfTheirOwnPhysicalStateMaps

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

/-- The same actual central angle gives one full Fréchet derivative
bound and a uniform strictly positive intrinsic graph pressure.
The slope vector is the one displayed in the original full-jet
equation, not a slope of a second chart or an auxiliary height. -/
theorem c30rTod5_one_uniform_actual_original_time_angle_and_clock_square_pay_the_real_old_roofs_full_slope_and_positive_conormal_pressure
    (M A L b:ℝ)(M1:1≤M)(A0:0≤A)(L0:0<L)(bp:0<b):
    ∃C≥0,∃m>0,∀(G:Cov2)(h:V→ℝ)(x:V)(n:E),
      let j:=actualGraphTiltedRepackImmersion h;
      let z:=j x;
      let B:=chartB G z;
      let V₀:=graphActualTemporalObserver G (axisRead 0) z;
      DifferentiableAt ℝ h x →
      (G z).transpose=G z→IsUnit (G z).det→
      (∃I:E≃L[ℝ]E,∀a c,B a c=graphMinkowskiPair (I a) (I c))→
      L≤graphActualClockSquare G (axisRead 0) z →
      b^2≤ -G z 0 0 →
      (∀i j,|G z i j|≤A) →
      B n n= -1→B n (eAxis 0)<0 →
      (∀u,B n (fderiv ℝ j x u)=0) →
      -B n V₀≤M →
      ‖fderiv ℝ h x‖≤C ∧ ‖(actualGraphFullJetDisplay h x).2.2‖≤C ∧
        m≤actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay h x):=by
  let Q:=M*Real.sqrt A/b
  have Q0:0≤Q:=div_nonneg (mul_nonneg ((by norm_num:0≤(1:ℝ)).trans M1) (Real.sqrt_nonneg _)) bp.le
  let C:=3*Q
  have C0:0≤C:=mul_nonneg (by norm_num) Q0
  let m:=(2*M*(Real.sqrt L)⁻¹)⁻¹^2
  have mp:0<m:=sq_pos_of_pos (inv_pos.mpr
    (mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le M1)) (inv_pos.mpr (Real.sqrt_pos.mpr L0))))
  refine ⟨C,C0,m,mp,?_⟩
  intro G h x n j z B V₀ hd sym unit lor th vin entries nn nt ort ang
  obtain ⟨d,p⟩:=c30rTod5_the_true_central_affine_time_angle_pays_the_same_graph_its_full_gradient_row_and_a_positive_pressure_floor
    G h x n M A L b A0 L0 bp hd sym unit lor th vin entries nn nt ort ang
  let q:=(actualGraphFullJetDisplay h x).2.2
  have col(i:Ix3):|q i|≤Q:=by
    rw [show q i=fderiv ℝ h x (endUnitAxis i) from actualGraph_same_regraph_actual_slope_in_Appendix_axis h x i]
    exact d i
  have qs:‖q‖≤C:=by
    rw [PiLp.norm_eq_of_L2]
    have sq:∑i:Ix3,‖q i‖^2≤C^2:=by
      calc
        _≤∑i:Ix3,Q^2:=Finset.sum_le_sum (fun i _=>by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (col i) _)
        _≤C^2:=by
          dsimp only [C]
          norm_num [Ix3,Finset.sum_const,nsmul_eq_mul]
          nlinarith only [sq_nonneg Q]
    exact (Real.sqrt_le_sqrt sq).trans_eq (Real.sqrt_sq C0)
  have norm:‖q‖=‖fderiv ℝ h x‖:=by
    change ‖horizonWrittenDualVector (fderiv ℝ h x)‖=_
    rw [horizon_written_dual_vector_norm]
  have rwx:(actualAxisRepack z).2=x:=by
    change (actualAxisRepack (actualAxisRepack.symm (h x,x))).2=x
    rw [actualAxisRepack.apply_symm_apply]
  have real:actualGraphNativeFullJetPressure G (actualGraphFullJetDisplay h x)=
      stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) z:=by
    unfold actualGraphNativeFullJetPressure stationaryGraphPressure actualGraphVerticalPhysicalSlope
    change (0-(G z)⁻¹ 0 0+2*(∑ i:Ix3,(G z)⁻¹ 0 i.succ*q i)-
      (∑ i:Ix3,∑ j:Ix3,(G z)⁻¹ i.succ j.succ*q i*q j))=_
    rw [rwx] <;> rfl
  exact ⟨norm ▸ qs,qs,real.symm ▸ p⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_uniform_actual_original_time_angle_and_clock_square_pay_the_real_old_roofs_full_slope_and_positive_conormal_pressure
