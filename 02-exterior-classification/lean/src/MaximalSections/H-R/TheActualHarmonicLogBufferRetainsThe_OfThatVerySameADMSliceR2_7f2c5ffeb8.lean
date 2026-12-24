import C30RTod5TheVerySameMatchedHarmonicProductWritesTheActualFarMetricAndPhysicalTimeOnItsOriginalLogRatioBufferR3
import C30RLead14SameFilledADMLorentzFamilyR3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford Tod3.Recovery
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel

variable {M S:Type*}[TopologicalSpace M][TopologicalSpace S][ChartedSpace E M][ChartedSpace V S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => C30RBase H

private theorem comparison_eta_pair (u v:E):actualFillingPair4 ηLorentzFour u v=graphMinkowskiPair v u:=by
  simp [actualFillingPair4,graphMinkowskiPair,ηLorentzFour,mpChartDiagonal,Matrix.diagonal_apply,
    Fin.sum_univ_four,Fin.sum_univ_three] <;> ring

/-- The real log-ratio comparison room retains the original physical
Lorentz signature from the same actual ADM Cartesian tensor. Its
coframe is exactly the old orthonormal coframe after the true
diagonal logarithmic differential, not a separate flat model. -/
theorem c30rTod5_the_genuine_harmonic_log_comparison_box_keeps_the_original_ADM_lorentz_coframe_under_its_actual_ratio_differential
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (k:OpenPartialHomeomorph Q V)(eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))
    (r:ℝ)(AF:C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r)
    (q:V)(ε:ℝ)(z:E)
    (far:r<‖actualGraphOuterDilation q ε (c30rTod5HarmonicLogSpatialReceiver z)‖):
    let G:=c30rTod5HarmonicLogWrittenMetric
      (fun y:V=>N.A.toPhysicalChart.metric (restTimeWrittenSlice τ (actualGraphOuterDilation q ε y)))
    (G z).det≠0 →
    ∃J:E≃L[ℝ]E,∀u v,chartB G z u v=graphMinkowskiPair (J u) (J v):=by
  intro G det
  obtain ⟨R,Rr,RP,RD,kt,ks,kS,ki,cut⟩:=AF
  let y:=actualGraphOuterDilation q ε (c30rTod5HarmonicLogSpatialReceiver z)
  let C:=(restMassActualSameOriginalWholeStationaryShear H τ N R RD).toPhysicalChart
  have mem:restTimeWrittenSlice τ y∈normActualRestPhysicalFarCoordinates R:=by
    change R<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice τ y)‖
    rw [rest_mass_actual_harmonic_slice_density_projection]
    exact lt_trans Rr far
  obtain ⟨J,Ju,Jr⟩:=C.LorentzFrame (restTimeWrittenSlice τ y) mem
  have m:C.metric=N.A.toPhysicalChart.metric:=
    (rest_mass_actual_same_original_whole_stationary_chart_literal_fields H τ N R RD).1
  let D:=c30rTod5HarmonicLogRatioDerivative z
  let K:=J*D
  have Rg:G z=D.transpose*C.metric (restTimeWrittenSlice τ y)*D:=by
    rw [m]
    have a:=c30rTod5_the_log_harmonic_gram_has_the_exact_true_diagonal_column_factors
      (fun y:V=>N.A.toPhysicalChart.metric (restTimeWrittenSlice τ (actualGraphOuterDilation q ε y))) z
    have p:(actualAxisRepack (c30rTod5HarmonicLogRatioShape z)).2=c30rTod5HarmonicLogSpatialReceiver z:=by
      apply PiLp.ext
      intro i
      change (c30rTod5HarmonicLogRatioShape z) i.succ=_
      fin_cases i <;> simp [c30rTod5HarmonicLogRatioShape,c30rTod5HarmonicLogSpatialReceiver,eAxis,endUnitAxis]
    dsimp only at a
    rw [p] at a
    exact a
  have Kread:G z=K.transpose*ηLorentzFour*K:=by
    rw [Rg,Jr,Matrix.transpose_mul]
    simp only [K,Matrix.mul_assoc]
  have Kunit:IsUnit K.det:=by
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    apply det
    rw [Kread,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hzero,zero_mul,mul_zero]
  obtain ⟨L,Lr⟩:=c30rLead14_written_nonsingular_matrix_is_its_own_continuous_coordinate_equiv K Kunit
  refine ⟨L,?_⟩
  intro u v
  have pair:chartB G z u v=actualFillingPair4 (G z) v u:=by
    rw [chartB_eval]
    unfold actualFillingPair4
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [pair,Kread,actualFilling_matrix_pair_same_congruence,Lr,Lr]
  exact comparison_eta_pair _ _

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_genuine_harmonic_log_comparison_box_keeps_the_original_ADM_lorentz_coframe_under_its_actual_ratio_differential
