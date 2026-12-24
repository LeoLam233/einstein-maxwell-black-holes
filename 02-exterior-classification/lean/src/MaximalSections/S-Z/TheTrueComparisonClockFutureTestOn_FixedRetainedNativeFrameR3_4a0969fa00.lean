import C30RTod5TheTrueFutureTestOfAnOriginalComparisonClockForcesItsActualDualVectorToBeStrictlyTimelikeWithoutAssumingAClockPressure
import C30RLead14OriginalCovectorSheetR2
import C30RTod5TheActualScaledInstalledRatioChartWithItsUnitJacobianPaysTheInvertibleFourColumnAndTheExactOriginalMetricBilinearGermR4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 0 in
/-- Strict physical future positivity is exactly sufficient for
the true strictly positive inverse pressure in an unchanged native
room; the covector and the matrix use the same four columns. -/
theorem c30rTod5_the_native_comparison_covector_on_the_true_future_cone_has_strict_pressure_in_that_very_same_matrix
    (G:Cov2)(σ:SpaceTimeModel→ℝ)(z T:SpaceTimeModel)
    (unit:IsUnit (G z).det)(sym:(G z).transpose=G z)
    (timelike:chartB G z T T<0)
    (future:∀v,chartB G z v v≤0→chartB G z v T<0→0<fderiv ℝ σ z v):
    0<graphActualClockSquare G σ z:=by
  let M:=G z
  let I:=M⁻¹
  let a:=graphActualClockCovector σ z
  let W:SpaceTimeModel:=WithLp.toLp 2 (I.mulVec a)
  have cols:(fun i=>W i)=I.mulVec a:=rfl
  have pair(u v:SpaceTimeModel):chartB G z u v=actualFillingPair4 M v u:=by
    rw [chartB_eval]
    unfold actualFillingPair4
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [M]
    ring
  have product:M.mulVec (fun i=>W i)=a:=by rw [cols,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ unit,Matrix.one_mulVec]
  have sy(u v:SpaceTimeModel):chartB G z u v=chartB G z v u:=
    c30rLead14_written_symm_of_same_matrix G z u v
      (fun i j=>congrArg (fun H:Matrix Ix4 Ix4 ℝ=>H j i) sym)
  have test(v:SpaceTimeModel):chartB G z W v=fderiv ℝ σ z v:=by
    rw [sy W v,pair v W,c30rLead14_filling_physical_pair_is_the_unchanged_matrix_action,product]
    change (∑i:Ix4,v i*(fderiv ℝ σ z (eAxis i)))=_
    conv_rhs => rw [←sum_smul_eAxis v]
    simp only [map_sum,map_smul,smul_eq_mul]
  have Tm:=c30rTod5_the_same_bilinear_future_cone_test_forces_the_actual_clock_dual_to_have_strictly_negative_square
    (chartB G z) sy T W timelike (fun v v₁ v₂=>by rw [test];exact future v v₁ v₂)
  have eq:chartB G z W W=a ⬝ᵥ I.mulVec a:=by
    rw [pair,c30rLead14_filling_physical_pair_is_the_unchanged_matrix_action,product,cols,dotProduct_comm]
  rw [eq] at Tm
  exact neg_pos.mpr Tm

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}

set_option maxHeartbeats 0 in
theorem c30rTod5_the_actual_temporal_comparison_clock_on_the_unchanged_spacetime_has_the_same_positive_native_graph_pressure_and_future_differential
    (X:SpaceTimeModel→M)(z:SpaceTimeModel)(G:Cov2)(σ:SpaceTimeModel→ℝ)(s:M→ℝ)
    (Xs:MDifferentiableAt STModel STModel X z)(ss:MDifferentiableAt STModel RModel s (X z))
    (J:Function.Bijective (mfderiv STModel STModel X z))
    (read:σ=ᶠ[𝓝 z]s∘X)
    (unit:IsUnit (G z).det)(sym:(G z).transpose=G z)
    (metric:∀u v,chartB G z u v=H.g (X z) (mfderiv STModel STModel X z u) (mfderiv STModel STModel X z v))
    (future:∀v:TVec (X z),FutureCausal H.g H.timeDirection (X z) v→
      0<actualStationaryRealTangent (mfderiv STModel RModel s (X z) v)):
    0<graphActualClockSquare G σ z ∧
    ∀v:SpaceTimeModel,FutureCausal H.g H.timeDirection (X z) (mfderiv STModel STModel X z v)→
      0<fderiv ℝ σ z v:=by
  let D:=mfderiv STModel STModel X z
  have pos(v:SpaceTimeModel)(fv:FutureCausal H.g H.timeDirection (X z) (D v)):0<fderiv ℝ σ z v:=by
    rw [read.fderiv_eq]
    have A:=mfderiv_comp_apply z ss Xs v
    rw [mfderiv_eq_fderiv] at A
    have hh:=future (D v) fv
    have B : actualStationaryRealTangent (mfderiv STModel RModel s (X z) (D v)) =
        fderiv ℝ (s∘X) z v := A.symm
    exact hh.trans_eq B
  obtain ⟨T,hT⟩:=J.2 (H.timeDirection (X z))
  refine ⟨?_,pos⟩
  apply c30rTod5_the_native_comparison_covector_on_the_true_future_cone_has_strict_pressure_in_that_very_same_matrix G σ z T unit sym
  · have eq:=metric T T
    rw [hT] at eq
    exact eq.trans_lt (H.timelike_direction (X z))
  · intro v hv hT'
    apply pos
    have hh:= (metric v T).symm.trans_lt hT'
    rw [hT] at hh
    exact ⟨(metric v v).symm.trans_le hv,hh⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_native_comparison_covector_on_the_true_future_cone_has_strict_pressure_in_that_very_same_matrix
#print axioms EMClassification.Tod4.c30rTod5_the_actual_temporal_comparison_clock_on_the_unchanged_spacetime_has_the_same_positive_native_graph_pressure_and_future_differential
