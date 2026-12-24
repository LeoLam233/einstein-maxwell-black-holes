import C30RTod5TheMeasuredInteriorAngleOfTheSameActualFiniteGraphSuppliesItsBoundedJetAndStrictPressureInTheTrueRegularSignedRoom
import C30RTod5TheTransportedPhysicalNormalOfTheActualNonstationaryRegraphProducesItsOwnWeightedComparisonChartAndFutureAngleR2
import C30RTod5TheSamePhysicalClockObserverIsBoundedOnEveryRegularFiniteColumnAfterItsLiteralInverseClockScalingR4
import integration_tod3.RestActualTrueHarmonicSlice

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.RestHarmonic Tod3.SpinClifford Tod3.SpinWeak Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

/-- In the affine-time chart the comparison observer is exactly
orthogonal to the three physical coordinate legs. Its pressure and
true angle therefore bound the actual graph's differential and
strict positive pressure, without an independent slope premise. -/
theorem c30rTod5_the_true_central_affine_time_angle_pays_the_same_graph_its_full_gradient_row_and_a_positive_pressure_floor
    (G:Cov2)(h:V→ℝ)(x:V)(n:E)(M A L b:ℝ)(A0:0≤A)(L0:0<L)(bp:0<b)
    (hs:DifferentiableAt ℝ h x):
    let j:=actualGraphTiltedRepackImmersion h
    let z:=j x
    let B:=chartB G z
    let V₀:=graphActualTemporalObserver G (axisRead 0) z
    let d:=(Real.sqrt L)⁻¹
    (G z).transpose=G z→IsUnit (G z).det→
    (∃I:E≃L[ℝ]E,∀a c,B a c=graphMinkowskiPair (I a) (I c))→
    L≤graphActualClockSquare G (axisRead 0) z →
    b^2≤ -G z 0 0 →
    (∀i j,|G z i j|≤A) →
    B n n= -1→B n (eAxis 0)<0 →
    (∀u,B n (fderiv ℝ j x u)=0) →
    -B n V₀≤M →
    (∀i:Ix3,|fderiv ℝ h x (endUnitAxis i)|≤M*Real.sqrt A/b) ∧
    (2*M*d)⁻¹^2≤stationaryGraphPressure G (actualGraphVerticalPhysicalSlope h) z:=by
  intro j z B V₀ d sym det lor qlow bb vals nn nt ort mm
  let Q:=graphActualClockSquare G (axisRead 0) z
  have Qp:0<Q:=L0.trans_le qlow
  have dp:0<d:=inv_pos.mpr (Real.sqrt_pos.mpr L0)
  have symm(a c:E):B a c=B c a:=
    c30rLead14_written_symm_of_same_matrix G z a c
      (fun i k=>(congrArg (fun A:Matrix Ix4 Ix4 ℝ=>A i k) sym).symm)
  obtain ⟨I,Iread⟩:=lor
  have pos(a:E)(an: B a a<0)(c:E)(ac:B a c=0)(cn:c≠0):0<B c c:=by
    by_contra! C
    have i0:I c≠0:=fun heq=>cn (I.injective (heq.trans I.map_zero.symm))
    have cA:B c a=0:=(symm c a).trans ac
    have s:=c30rLead14_minkowski_causal_perp_written (I c) (I a) i0
      (Iread c c ▸ C) (Iread c a ▸ cA)
    rw [←Iread a a] at s
    exact (not_le_of_gt an) s
  have e (i j:Ix4):B (eAxis i) (eAxis j)=G z i j:=by
    change chartB G z (eAxis i) (eAxis j)=G z i j
    simp [chartB_eval,eAxis]
  have kn:B (eAxis 0) (eAxis 0)<0:=by
    rw [e]
    nlinarith only [bb,sq_pos_of_pos bp]
  have f0:0<fderiv ℝ (axisRead 0) z (eAxis 0):=by
    rw [(axisRead 0).fderiv]
    norm_num [axisRead,eAxis]
  have ang:1≤ -B n V₀:=
    c30rTod5_the_true_regraph_normal_and_temporal_wall_observer_have_the_same_future_unit_angle_from_the_same_physical_time_leg
      G (axisRead 0) z n (eAxis 0) det sym Qp nn kn nt f0 I Iread
  have vunit:B V₀ V₀= -1:=actualGraph_temporalObserver_unit G (axisRead 0) z det Qp
  have vread(a:E):B V₀ a= -(axisRead 0 a)/Real.sqrt Q:=by
    rw [symm V₀ a]
    change chartB G z a (graphActualTemporalObserver G (axisRead 0) z)=_
    rw [c30rTod5_the_temporal_observer_of_the_actual_written_clock_pairs_with_the_full_same_clock_covector
      G (axisRead 0) z a det Qp,(axisRead 0).fderiv]
  have vk:|B V₀ (eAxis 0)|≤d:=by
    rw [vread,abs_div,abs_neg,abs_of_pos (Real.sqrt_pos.mpr Qp)]
    have kk:axisRead 0 (eAxis 0)=1:=by simp [axisRead,eAxis]
    rw [kk,abs_one,one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr L0) (Real.sqrt_le_sqrt qlow)
  have col(i:Ix3):|B V₀ (actualAxisRepack.symm (0,endUnitAxis i))|≤0 ∧
      B (actualAxisRepack.symm (0,endUnitAxis i)) (actualAxisRepack.symm (0,endUnitAxis i))+
        (B V₀ (actualAxisRepack.symm (0,endUnitAxis i)))^2≤(Real.sqrt A)^2:=by
    have ax:actualAxisRepack.symm (0,endUnitAxis i)=eAxis i.succ:=by
      apply actualAxisRepack.injective
      rw [actualAxisRepack.apply_symm_apply]
      apply Prod.ext
      · change 0=eAxis i.succ 0
        simp [eAxis,Ne.symm (Fin.succ_ne_zero i)]
      · apply PiLp.ext
        intro t
        change endUnitAxis i t=eAxis i.succ t.succ
        simp [endUnitAxis,eAxis,eq_comm]
    have v0:B V₀ (eAxis i.succ)=0:=by rw [vread];simp [axisRead,eAxis,Ne.symm (Fin.succ_ne_zero i)]
    rw [ax,v0,e,abs_zero,zero_pow (by decide),add_zero,Real.sq_sqrt A0]
    exact ⟨le_rfl,(le_abs_self _).trans (vals i.succ i.succ)⟩
  have angle:-B V₀ n∈Icc 1 M:=by rw [symm V₀ n];exact ⟨ang,mm⟩
  have out:=c30rTod5_the_same_regular_finite_half_graph_needs_only_its_own_measured_angle_to_pay_its_actual_first_jet_and_pressure
    G h x n V₀ M b d 0 (Real.sqrt A) bp dp le_rfl (Real.sqrt_nonneg _) hs sym det symm pos
    nn vunit angle (by rw [e];exact bb) vk nt col ort
  refine ⟨fun i=>?_,out.2.2.1⟩
  have read:(actualGraphFullJetDisplay h x).2.2 i=fderiv ℝ h x (endUnitAxis i):=
    actualGraph_same_regraph_actual_slope_in_Appendix_axis h x i
  have v:=out.1 i
  rw [read,add_zero] at v
  exact v

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_central_affine_time_angle_pays_the_same_graph_its_full_gradient_row_and_a_positive_pressure_floor
