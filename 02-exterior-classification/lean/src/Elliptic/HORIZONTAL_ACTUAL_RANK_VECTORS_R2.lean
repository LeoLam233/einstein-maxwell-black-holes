import TOD4_HORIZONTAL_ACTUAL_COVECTOR_SLOTS_R2
import TOD4_WEDGE_STRESS_ON_VECTORS_R2
import integration_tod3.StationaryActualTimeChartBasis

/-! Pointwise evaluation of the actual registered real rank pull on
arbitrary moving vectors. It uses the same written form and same
w, not the axis array as a substitute for its pullback. -/
namespace EMClassification.Tod4
open Tod3.StationaryRicci Tod3.StationaryTransform Tod3.ChartCovariance
open scoped Matrix BigOperators
noncomputable section

theorem actualHorizontalChartB_frameEval (B : Cov2) (x u v : SpaceTimeModel) :
    chartB B x u v=frameTwoEval (B x) u.ofLp v.ofLp := by
  rw [frameTwoEval_read]
  conv_lhs => rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul,chartB_axes,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actualHorizontalRank_mulVec
    (T w u : Ix4→ℝ) (D : ℝ) :
    actualRankA T w D *ᵥ u = u+((∑ i : Ix4,w i*u i)/D) • T := by
  funext j
  rw [actualRankA,Matrix.add_mulVec,Matrix.one_mulVec]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,rankTerm_slot,dotProduct]
  congr 1
  simp only [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actualRankUnscaled_real_on_arbitrary
    (T w : SpaceTimeModel→Ix4→ℝ) (D : SpaceTimeModel→ℝ)
    (H : SpaceTimeModel→Two) (x u v : SpaceTimeModel) :
    chartB (fun y => complexReMatrix (rankUnscaledField T w D H y)) x u v =
      chartB (fun y => complexReMatrix (H y)) x
        (u+(actualWrittenOneLinear (w x) u/D x) • (WithLp.toLp 2 (T x)))
        (v+(actualWrittenOneLinear (w x) v/D x) • (WithLp.toLp 2 (T x))) := by
  let A := actualRankA (T x) (w x) (D x)
  have hM : complexReMatrix (rankUnscaledField T w D H x)=
      A.transpose*complexReMatrix (H x)*A := by
    apply Matrix.ext
    intro i j
    exact actual_rank_complex_as_real_Pull A (H x) i j
  rw [actualHorizontalChartB_frameEval,actualHorizontalChartB_frameEval,hM,frameTwoEval_pull]
  simp only [A,actualHorizontalRank_mulVec,actualWrittenOneLinear_value]
  rfl

theorem actualStationTime_as_axis : (WithLp.toLp 2 stationTime : SpaceTimeModel)=eAxis 0 := by
  apply PiLp.ext
  intro i
  change (if i=0 then (1:ℝ) else 0)=(if i=0 then 1 else 0)
  rfl

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualHorizontalChartB_frameEval
#print axioms EMClassification.Tod4.actualHorizontalRank_mulVec
#print axioms EMClassification.Tod4.actualRankUnscaled_real_on_arbitrary
#print axioms EMClassification.Tod4.actualStationTime_as_axis