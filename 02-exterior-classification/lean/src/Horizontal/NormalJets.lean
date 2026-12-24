import C30RSeatHorizontalFirstJets
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2
import Mathlib.Analysis.Matrix.Normed

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section

abbrev C30RGraphDatum := (Matrix Ix4 Ix4 ℝ)×(Ix3→ℝ)
def c30rNormalFromDatum (i : Ix4) (v : C30RGraphDatum) : ℝ :=
  ((∑ j : Ix3,v.1⁻¹ i j.succ*v.2 j)-v.1⁻¹ i 0)/Real.sqrt (c30rPRead v.1⁻¹ v.2)

theorem c30rNormalDataSmooth (i : Ix4) (v : C30RGraphDatum) (hu : IsUnit v.1.det) (hp : 0<c30rPRead v.1⁻¹ v.2) :
    ContDiffAt ℝ ∞ (c30rNormalFromDatum i) v := by
  let U : Set C30RGraphDatum := {t | t.1.det≠0}
  have coef (a b : Ix4) : ContDiff ℝ ∞ (fun t:C30RGraphDatum=>t.1 a b) := by fun_prop
  have sc (a : Ix3) : ContDiffAt ℝ ∞ (fun t:C30RGraphDatum=>t.2 a) v := by fun_prop
  have dc : Continuous (fun t:C30RGraphDatum=>t.1.det) :=
    (contDiffOn_univ.mp (actualMatrix_det_contDiffOn univ (fun t:C30RGraphDatum=>t.1) (fun a b=>(coef a b).contDiffOn))).continuous
  have hU : U∈𝓝 v := (isOpen_ne_fun dc continuous_const).mem_nhds (isUnit_iff_ne_zero.mp hu)
  have iv (a b : Ix4) : ContDiffAt ℝ ∞ (fun t:C30RGraphDatum=>t.1⁻¹ a b) v :=
    (actualMatrix_inverse_coefficient_contDiffOn U (fun t:C30RGraphDatum=>t.1) (fun a b=>(coef a b).contDiffOn) (fun _ h=>h) a b).contDiffAt hU
  have row (a : Ix4) : ContDiffAt ℝ ∞ (fun t:C30RGraphDatum=>∑ j:Ix3,t.1⁻¹ a j.succ*t.2 j) v :=
    ContDiffAt.sum (fun j _=>(iv a j.succ).mul (sc j))
  have pp : ContDiffAt ℝ ∞ (fun t:C30RGraphDatum=>c30rPRead t.1⁻¹ t.2) v :=
    ((contDiffAt_const.sub (iv 0 0)).add (contDiffAt_const.mul (row 0))).sub (ContDiffAt.sum (fun j _=>
      ContDiffAt.sum (fun k _=>((iv j.succ k.succ).mul (sc j)).mul (sc k))))
  exact ((row i).sub (iv i 0)).div (pp.sqrt hp.ne') (Real.sqrt_pos.mpr hp).ne'

def c30rMetricSlope (G : Cov2) (p : GraphSlopeField) : SpaceTimeModel→C30RGraphDatum := fun z=>(G z,p z)

theorem c30rNormalDatumReadsActual (G : Cov2) (p : GraphSlopeField) (i : Ix4) :
    (fun z=>stationaryGraphNormalCoord G p z i)=c30rNormalFromDatum i∘c30rMetricSlope G p := rfl

theorem c30rPositiveGraphHasMetricUnit (G : Cov2) (p : GraphSlopeField) (z : SpaceTimeModel)
    (hp : 0<stationaryGraphPressure G p z) : IsUnit (G z).det := by
  by_contra bad
  simp only [stationaryGraphPressure,Matrix.nonsing_inv_apply_not_isUnit _ bad,Matrix.zero_apply,zero_mul,mul_zero,
    sub_zero,add_zero,Finset.sum_const_zero] at hp
  exact (lt_irrefl 0) hp

theorem c30rNormalReadsActualJet (G : Cov2) (p : GraphSlopeField) (z : SpaceTimeModel)
    (hp : 0<stationaryGraphPressure G p z) (diff : DifferentiableAt ℝ (c30rMetricSlope G p) z) (i a : Ix4) :
    chartPartial (fun y=>stationaryGraphNormalCoord G p y i) z a =
      fderiv ℝ (c30rNormalFromDatum i) (c30rMetricSlope G p z) (fderiv ℝ (c30rMetricSlope G p) z (eAxis a)) := by
  have h := (c30rNormalDataSmooth i (c30rMetricSlope G p z) (c30rPositiveGraphHasMetricUnit G p z hp) hp).differentiableAt (by simp)
  rw [c30rNormalDatumReadsActual,chartPartial,fderiv_comp z h diff]
  rfl

#print axioms c30rNormalDataSmooth
#print axioms c30rNormalReadsActualJet
end
end EMClassification.Tod4
