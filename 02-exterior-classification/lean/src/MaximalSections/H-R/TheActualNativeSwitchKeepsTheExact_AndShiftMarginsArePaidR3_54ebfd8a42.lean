import C30RTod5GenuineNativeTemporalCutoffHasBothExactPhysicalEndsR3
import C30RTod5TheSamePhysicalCappedTubesProduceTheModelOfTheActualTruncationR4

namespace EMClassification.Tod4
open Set Function Matrix ContinuousLinearMap
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

/-- Read the actual stationary shear on an unscaled time-one tangent.
The difference of the two true written shifts, not either separately
large coordinate shift, is the only positive contribution. -/
theorem c30rTod5_the_true_adm_cutoff_reads_its_four_dimensional_time_one_model_velocity_by_the_actual_shift_difference
    (G H:Matrix Ix4 Ix4 ℝ)(χ:ℝ):
    let d:=fun i:Ix3=>actualFillingReadOriginalADMShift G i-actualFillingReadOriginalADMShift H i
    let V:SpaceTimeModel:=WithLp.toLp 2 (Fin.cases (1:ℝ) (fun i=> -actualFillingReadOriginalADMShift H i))
    let a:=c30rTod5NativeTemporalEndpointMixedSquaredLapse G H χ
    let h:=c30rTod5NativeTemporalEndpointMixedGram G H χ
    actualFillingPair4 (c30rTod5GenuineNativeTemporalCutoff G H χ) V V=
      -a+(1-χ)^2*spinPhysicalQuadratic h d ∧ V 0=1:=by
  intro d V a h
  let Z:=c30rTod5NativeTemporalEndpointMixedShift G H χ
  let K:=c30rTod5ActualTimeSpatialBlock (-a) h
  let J:=actualFillingADMShear Z 1
  let D:=actualFillingHeightMatrixApply J V
  have hJ:J=1+rankTerm (actualFillingADMSpatialShift Z) actualFillingADMTimeCovector:=by
    simp only [J,actualFillingADMShear,actualRankA,one_mul,div_one]
  have Jv(i:Ix4):D i=V i+actualFillingADMSpatialShift Z i*V 0:=by
    change (J.mulVec (fun j=>V j)) i=_
    rw [hJ,Matrix.add_mulVec,Matrix.one_mulVec,Pi.add_apply]
    congr 1
    change (∑ j : Ix4,rankTerm (actualFillingADMSpatialShift Z) actualFillingADMTimeCovector i j*V j)=_
    rw [Fin.sum_univ_succ]
    simp only [rankTerm_slot,actualFillingADMTimeCovector,Fin.cases_zero,Fin.cases_succ,
      mul_one,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  have one:V 0=1:=rfl
  have tt:D 0=1:=by
    rw [Jv,one]
    simp only [actualFillingADMSpatialShift,Fin.cases_zero,zero_mul,add_zero]
  have ss(i:Ix3):D i.succ=(1-χ)*d i:=by
    rw [Jv,one,mul_one]
    change -actualFillingReadOriginalADMShift H i+((1-χ)*actualFillingReadOriginalADMShift G i+
      χ*actualFillingReadOriginalADMShift H i)=(1-χ)*(actualFillingReadOriginalADMShift G i-actualFillingReadOriginalADMShift H i)
    ring
  refine ⟨?_,one⟩
  change actualFillingPair4 (1 • (J.transpose*K*J)) V V=_
  rw [one_smul,actualFilling_matrix_pair_same_congruence]
  change actualFillingPair4 K D D=_
  unfold actualFillingPair4
  rw [Fin.sum_univ_succ]
  have t:(∑ j : Ix4,K 0 j*D j)= -a:=by
    rw [Fin.sum_univ_succ]
    simp only [K,c30rTod5ActualTimeSpatialBlock,Fin.cases_zero,Fin.cases_succ,tt,mul_one,zero_mul,
      Finset.sum_const_zero,add_zero]
  have p(i:Ix3):(∑ j : Ix4,K i.succ j*D j)=∑ j:Ix3,h i j*((1-χ)*d j):=by
    rw [Fin.sum_univ_succ]
    simp only [K,c30rTod5ActualTimeSpatialBlock,Fin.cases_zero,Fin.cases_succ,zero_mul,zero_add,ss]
  simp only [t,p,tt,ss,mul_one]
  congr 1
  unfold spinPhysicalQuadratic
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The original and model lapse bounds and their two spatial prices
suffice for the same actual timelike stationary travel direction
through every value of the real cutoff. Cone stability is applied
to the ADM interpolation itself, not to a falsely asserted convexity
of the space of Lorentzian metrics. -/
theorem c30rTod5_the_same_model_corotating_column_is_timelike_through_the_entire_native_switch
    (G H:Matrix Ix4 Ix4 ℝ)(χ A:ℝ)(χI:χ∈Icc (0:ℝ) 1)(A0:0<A)
    (G0:A≤c30rTod5NativeTemporalEndSquaredLapse G)(H0:A≤c30rTod5NativeTemporalEndSquaredLapse H)
    (d:Ix3→ℝ)(dEq:∀i,d i=actualFillingReadOriginalADMShift G i-actualFillingReadOriginalADMShift H i)
    (Gp:spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric G) d≤A/2)
    (Hp:spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric H) d≤A/2):
    let V:SpaceTimeModel:=WithLp.toLp 2 (Fin.cases (1:ℝ) (fun i=> -actualFillingReadOriginalADMShift H i))
    actualFillingPair4 (c30rTod5GenuineNativeTemporalCutoff G H χ) V V≤ -A/2 ∧ V 0=1 :=by
  intro V
  let a:=c30rTod5NativeTemporalEndpointMixedSquaredLapse G H χ
  let h:=c30rTod5NativeTemporalEndpointMixedGram G H χ
  have e:=c30rTod5_the_true_adm_cutoff_reads_its_four_dimensional_time_one_model_velocity_by_the_actual_shift_difference G H χ
  have pay:actualFillingPair4 (c30rTod5GenuineNativeTemporalCutoff G H χ) V V=
    -a+(1-χ)^2*spinPhysicalQuadratic h d:=by
    rw [show d=(fun i=>actualFillingReadOriginalADMShift G i-actualFillingReadOriginalADMShift H i) from funext dEq]
    exact e.1
  have hc:0≤1-χ:=sub_nonneg.mpr χI.2
  have hs:(1-χ)^2≤1:=by nlinarith only [χI.1,χI.2,mul_nonneg χI.1 hc]
  have ha:A≤a:=by
    have L:=mul_le_mul_of_nonneg_left G0 hc
    have R:=mul_le_mul_of_nonneg_left H0 χI.1
    change A≤(1-χ)*c30rTod5NativeTemporalEndSquaredLapse G+χ*c30rTod5NativeTemporalEndSquaredLapse H
    linarith only [L,R]
  have q:spinPhysicalQuadratic h d≤A/2:=by
    have mix:spinPhysicalQuadratic h d=(1-χ)*spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric G) d+
      χ*spinPhysicalQuadratic (actualFillingAdaptedSpatialMetric H) d:=by
      simp only [h,c30rTod5NativeTemporalEndpointMixedGram,spinPhysicalQuadratic,Matrix.add_apply,
        Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [mix]
    have gm:=mul_le_mul_of_nonneg_left Gp hc
    have hm:=mul_le_mul_of_nonneg_left Hp χI.1
    linarith only [gm,hm]
  have a₂:0≤A/2:=(half_pos A0).le
  have sqA:(1-χ)^2*(A/2)≤(1:ℝ)*(A/2):=mul_le_mul_of_nonneg_right hs a₂
  rw [one_mul] at sqA
  have qp:(1-χ)^2*spinPhysicalQuadratic h d≤A/2:=
    (mul_le_mul_of_nonneg_left q (sq_nonneg _)).trans sqA
  refine ⟨?_,e.2⟩
  rw [pay]
  linarith only [ha,qp]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_adm_cutoff_reads_its_four_dimensional_time_one_model_velocity_by_the_actual_shift_difference
#print axioms EMClassification.Tod4.c30rTod5_the_same_model_corotating_column_is_timelike_through_the_entire_native_switch
