import C30RTod5TheTrueOpenGraphClockAndSameMetricPullbackPayTheirFullActualPressureAndCurvatureAfterOnePhysicalRechartR5
import TOD4_EMSTRESS_MATRIX_COVARIANCE_R2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-- A graph's stationary weak test contracts its true conormal
flux against the same physical test covector. The determinant
of a stationary Cartesian rewrite appears once in its numerator
and once in its reference measure, hence cancels exactly rather
than changing the graph atlas or comparing a different height. -/
theorem c30rTod5_the_same_original_weak_stationary_test_is_one_scalar_in_both_actual_native_and_harmonic_chart_readings
    (G H:Cov2)(x y:SpaceTimeModel)(p q:GraphSlopeField)
    (J K:Matrix Ix4 Ix4 ℝ)(jk:J*K=1)(kj:K*J=1)
    (hg:IsUnit (G x).det)(hh:IsUnit (H y).det)
    (sg:((G x)⁻¹).transpose=(G x)⁻¹)(sh:((H y)⁻¹).transpose=(H y)⁻¹)
    (met:H y=J.transpose*G x*J)
    (dgraph:actualFillingTimeGraphConormal (q y)=
      J.transpose.mulVec (actualFillingTimeGraphConormal (p x)))
    (hp:0<stationaryGraphPressure H q y)
    (testOld testNew:Ix4→ℝ)(test:testNew=J.transpose.mulVec testOld)
    (refOld refNew:ℝ)(rP:0<refOld)(vol:refNew= |J.det| * refOld):
    let T:=testOld ⬝ᵥ (fun i=>stationaryGraphNormalCoord G p x i)
    let S:=testNew ⬝ᵥ (fun i=>stationaryGraphNormalCoord H q y i)
    0<stationaryGraphPressure G p x ∧
    chartVolumeDensity G x*T/refOld=chartVolumeDensity H y*S/refNew:=by
  intro T S
  have kjd:K.det*J.det=1:=by 
    rw [←Matrix.det_mul,kj,Matrix.det_one]
  have jn:J.det≠0:=by intro h;rw [h,mul_zero] at kjd;norm_num at kjd
  have kl:J.transpose*K.transpose=1:=by rw [←Matrix.transpose_mul,kj,Matrix.transpose_one]
  have gr:=actualInverseMetric_congruence (G x) (H y) J hg hh (isUnit_iff_ne_zero.2 jn) met
  have D:(H y)⁻¹=K*(G x)⁻¹*K.transpose:=by
    calc
      _=K*(J*(H y)⁻¹*J.transpose)*K.transpose:=by
        calc
          _=(K*J)*(H y)⁻¹*(J.transpose*K.transpose):=by rw [kj,kl,one_mul,mul_one]
          _=_:=by noncomm_ring
      _=_:=by rw [gr]
  have dc:actualFillingTimeGraphConormal (q y)=(1:ℝ) • J.transpose.mulVec (actualFillingTimeGraphConormal (p x)):=by
    simpa only [one_smul] using dgraph
  obtain ⟨P,_,N⟩:=c30rTod5_the_actual_scaled_graph_pressure_and_normal_transport_with_only_the_literal_conormal_and_the_same_metric_scale
      G H x y p q J K 1 1 zero_lt_one zero_lt_one jk sg sh (by simpa only [one_pow,one_smul] using D) dc hp
  have e:S=T:=by
    dsimp only [S,T]
    rw [test,actualFilling_dot_pair_transpose_vector,N,one_smul]
  have A:chartVolumeDensity H y=|J.det| * chartVolumeDensity G x:=by
    unfold chartVolumeDensity
    rw [met,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    rw [show J.det*(G x).det*J.det=J.det^2*(G x).det by ring,
      abs_mul,abs_of_nonneg (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  refine ⟨P,?_⟩
  rw [vol,A,e]
  field_simp [(abs_pos.2 jn).ne',rP.ne'] <;> ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_weak_stationary_test_is_one_scalar_in_both_actual_native_and_harmonic_chart_readings
