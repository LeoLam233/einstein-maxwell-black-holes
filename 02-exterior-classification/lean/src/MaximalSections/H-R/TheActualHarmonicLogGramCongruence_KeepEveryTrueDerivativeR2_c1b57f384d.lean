import C30RTod5TheOriginalHarmonicLogReceivingChartPaysTheActualSpatialProjectionAndFirstDerivativeInTheSameCartesianAxes

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ

def c30rTod5HarmonicLogAxisFactor (z:E)(i:Ix4):ℝ :=
  if i=1 then (axisRead 1 z)⁻¹ else 1

def c30rTod5HarmonicLogWrittenEntryFactor (i j:Ix4)(z:E):ℝ :=
  c30rTod5HarmonicLogAxisFactor z i*c30rTod5HarmonicLogAxisFactor z j

def c30rTod5HarmonicLogWrittenMetric (B:SpaceModel→Mat)(z:E):Mat :=
  fun i j=>c30rTod5HarmonicLogWrittenEntryFactor i j z*B (c30rTod5HarmonicLogSpatialReceiver z) i j

theorem c30rTod5_the_log_harmonic_gram_has_the_exact_true_diagonal_column_factors
    (B:SpaceModel→Mat)(z:E):
    let D:=c30rTod5HarmonicLogRatioDerivative z
    c30rTod5HarmonicLogWrittenMetric B z=
      D.transpose*B (actualAxisRepack (c30rTod5HarmonicLogRatioShape z)).2*D := by
  intro D
  have P:(actualAxisRepack (c30rTod5HarmonicLogRatioShape z)).2=c30rTod5HarmonicLogSpatialReceiver z:=by
    apply PiLp.ext
    intro i
    change (c30rTod5HarmonicLogRatioShape z) i.succ = _
    fin_cases i <;> simp [c30rTod5HarmonicLogRatioShape,c30rTod5HarmonicLogSpatialReceiver,eAxis,endUnitAxis]
  rw [P]
  unfold D c30rTod5HarmonicLogRatioDerivative
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [c30rTod5HarmonicLogWrittenMetric,c30rTod5HarmonicLogWrittenEntryFactor,c30rTod5HarmonicLogAxisFactor,
      Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_four,Matrix.diagonal_apply] <;> ring

theorem c30rTod5_the_actual_harmonic_log_column_factors_and_their_metric_entry_products_are_smooth_at_all_positive_ratios :
    (∀i,ContDiffOn ℝ ∞ (fun z:E=>c30rTod5HarmonicLogAxisFactor z i) {z:E|0<axisRead 1 z}) ∧
      ∀i j,ContDiffOn ℝ ∞ (c30rTod5HarmonicLogWrittenEntryFactor i j) {z:E|0<axisRead 1 z}:=by
  have smoothLeg (i:Ix4):ContDiffOn ℝ ∞ (fun z:E=>c30rTod5HarmonicLogAxisFactor z i) {z:E|0<axisRead 1 z}:=by
    by_cases h:i=1
    · subst i
      simp only [c30rTod5HarmonicLogAxisFactor,if_pos rfl]
      exact fun z Z=>((axisRead 1).contDiff.contDiffAt.inv (show 0<axisRead 1 z from Z).ne').contDiffWithinAt
    · simp only [c30rTod5HarmonicLogAxisFactor,h,if_false]
      exact contDiffOn_const
  exact ⟨smoothLeg,fun i j=>(smoothLeg i).mul (smoothLeg j)⟩

/-- A compact buffer controls the literal contractions, not any
geometry of a hypothetical graph. One constant works simultaneously
for the diagonal-factor legs and for each of their twice differentiated
products used by the original sixteen metric slots. -/
theorem c30rTod5_one_fixed_compact_positive_ratio_buffer_bounds_each_true_log_Gram_factor_and_all_its_first_and_second_coordinate_derivatives
    (K:Set E)(Kc:IsCompact K)(kp:∀z∈K,0<axisRead 1 z):
    ∃A≥1,∀z∈K,∀i j:Ix4,
      let a:=c30rTod5HarmonicLogWrittenEntryFactor i j
      |a z|≤A ∧
      (∀u:Ix4,|fderiv ℝ a z (eAxis u)|≤A) ∧
      ∀u v:Ix4,|fderiv ℝ (fun y:E=>fderiv ℝ a y (eAxis u)) z (eAxis v)|≤A:=by
  classical
  let U:Set E:={z|0<axisRead 1 z}
  have Uo:IsOpen U:=isOpen_Ioi.preimage (axisRead 1).continuous
  let a:=c30rTod5HarmonicLogWrittenEntryFactor
  have S(i j:Ix4):ContDiffOn ℝ ∞ (a i j) U:=
    c30rTod5_the_actual_harmonic_log_column_factors_and_their_metric_entry_products_are_smooth_at_all_positive_ratios.2 i j
  have V(i j u:Ix4):ContDiffOn ℝ ∞ (fun z:E=>fderiv ℝ (a i j) z (eAxis u)) U:=
    ((S i j).fderiv_of_isOpen Uo (m:=∞) (by simp)).clm_apply contDiffOn_const
  have W(i j u v:Ix4):ContDiffOn ℝ ∞ (fun z:E=>fderiv ℝ (fun y:E=>fderiv ℝ (a i j) y (eAxis u)) z (eAxis v)) U:=
    ((V i j u).fderiv_of_isOpen Uo (m:=∞) (by simp)).clm_apply contDiffOn_const
  let J:= (Ix4×Ix4)⊕((Ix4×Ix4×Ix4)⊕(Ix4×Ix4×Ix4×Ix4))
  let F:J→E→ℝ
    | .inl (i,j) => a i j
    | .inr (.inl (i,j,u)) => fun z=>fderiv ℝ (a i j) z (eAxis u)
    | .inr (.inr (i,j,u,v)) => fun z=>fderiv ℝ (fun y:E=>fderiv ℝ (a i j) y (eAxis u)) z (eAxis v)
  have C (d:J):ContinuousOn (F d) U:=by
    rcases d with ⟨i,j⟩|⟨i,j,u⟩|⟨i,j,u,v⟩
    · exact (S i j).continuousOn
    · exact (V i j u).continuousOn
    · exact (W i j u v).continuousOn
  have M (d:J):∃A≥0,∀z∈K,|F d z|≤A:=by
    by_cases H:K.Nonempty
    · obtain ⟨w,W,Max⟩:=Kc.exists_isMaxOn H ((C d).mono kp).abs
      exact ⟨|F d w|,abs_nonneg _,fun z hz=>Max hz⟩
    · exact ⟨0,le_rfl,fun z hz=>(H ⟨z,hz⟩).elim⟩
  choose A A0 Aread using M
  let B:=1+∑d:J,A d
  refine ⟨B,le_add_of_nonneg_right (Finset.sum_nonneg (fun d _=>A0 d)),?_⟩
  intro z hz i j b
  have ag(d:J):|F d z|≤B:=calc
    _≤A d:=Aread d z hz
    _≤∑i:J,A i:=Finset.single_le_sum (fun i _=>A0 i) (Finset.mem_univ d)
    _≤B:=by dsimp [B];linarith
  exact ⟨ag (.inl (i,j)),fun u=>ag (.inr (.inl (i,j,u))),fun u v=>ag (.inr (.inr (i,j,u,v)))⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_log_harmonic_gram_has_the_exact_true_diagonal_column_factors
#print axioms EMClassification.Tod4.c30rTod5_one_fixed_compact_positive_ratio_buffer_bounds_each_true_log_Gram_factor_and_all_its_first_and_second_coordinate_derivatives
