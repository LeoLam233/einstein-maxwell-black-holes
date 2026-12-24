import C30RSeatHorizontalTrueKillingLapse
import C30RSeatHorizontalGaussSkew
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



/-- The stationary Killing equation on the *true* lapse pair, in any
non-orthonormal horizontal frame. The antisymmetric bracket fee makes
the acceleration d(log N)+Z, with no independent acceleration law. -/
theorem c30rMeasuredKillingSplitDeterminesItsAcceleration (A:Cov2) (n:SpaceTimeModel→SpaceTimeModel)
    (z Y:SpaceTimeModel) (E:Ix3→SpaceTimeModel) (X:Ix3→ℝ) (N:ℝ) (Ω:Matrix Ix3 Ix3 ℝ)
    (jet:MetricJetAt A z) (det:(A z).det≠0) (sy:∀x,(A x).transpose=A x)
    (nd:DifferentiableAt ℝ n z) (unit:∀ᶠ t in 𝓝 z,chartB A t (n t) (n t)= -1)
    (st:∀ᶠ t:ℝ in 𝓝 0,A (normChartLine z Y t)=A z ∧ n (normChartLine z Y t)=n z)
    (split:Y=N • n z+∑i,X i • E i)
    (skew:∀i j,chartB A z (chartCovariantVectorSlot A n z (E i)) (E j)-
      chartB A z (chartCovariantVectorSlot A n z (E j)) (E i)=N*Ω i j) (i:Ix3):
    let L:=fun y=> -chartB A y (n y) Y
    N*chartB A z (chartCovariantVectorSlot A n z (n z)) (E i)=fderiv ℝ L z (E i)+N*∑j,X j*Ω i j := by
  intro L
  let B:=chartCovariantVectorSlot A n z
  let T:=chartCovariantVectorSlot A (fun _=>Y) z
  have sym:=c30rJetMetricPairSym A z (sy z)
  obtain ⟨kill,move⟩:=c30rWrittenStationaryClockKillsMetricAndCommutesWithNormal A n z Y jet det sy nd st
  change B Y=T (n z) at move
  have dL:DifferentiableAt ℝ L z:=by
    change DifferentiableAt ℝ (fun y=> -chartB A y (n y) Y) z
    apply DifferentiableAt.neg;simp_rw [chartB_eval]
    exact DifferentiableAt.fun_sum (fun a _=>DifferentiableAt.fun_sum (fun b _=>(jet a b).mul (((axisRead a).differentiableAt.comp z nd).mul_const (Y b))))
  have dd:=c30rNativeLeviCivitaPairAlong A n (fun _=>Y) z (E i) jet det sy nd (differentiableAt_const Y)
  have der:fderiv ℝ L z (E i)= -(chartB A z (B (E i)) Y+chartB A z (n z) (T (E i))):=
    (norm_chart_line_differentiates L (E i) dL).unique dd.neg
  have n0:chartB A z (B (E i)) (n z)=0:=by rw [sym];exact c30rOriginalUnitNormalKillsActualNormalDerivative A n z (E i) jet det sy nd unit
  have yg:chartB A z (B (E i)) Y=∑j,X j*chartB A z (B (E i)) (E j):=by nth_rewrite 1 [split];simp only [map_add,map_smul,map_sum,smul_eq_mul,n0,mul_zero,zero_add]
  have k:=kill (n z) (E i)
  change chartB A z (T (n z)) (E i)+chartB A z (n z) (T (E i))=0 at k
  rw [←move] at k
  have ty:chartB A z (B Y) (E i)=N*chartB A z (B (n z)) (E i)+∑j,X j*chartB A z (B (E j)) (E i):=by
    nth_rewrite 1 [split];simp only [map_add,map_smul,map_sum,_root_.add_apply,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  have sum:(∑j,X j*chartB A z (B (E i)) (E j))-(∑j,X j*chartB A z (B (E j)) (E i))=N*∑j,X j*Ω i j:=by
    rw [←Finset.sum_sub_distrib,Finset.mul_sum];apply Finset.sum_congr rfl;intro j hj
    rw [←mul_sub,show chartB A z (B (E i)) (E j)-chartB A z (B (E j)) (E i)=N*Ω i j from skew i j];ring
  rw [yg] at der;rw [ty] at k
  change N*chartB A z (B (n z)) (E i)=_
  linarith only [der,k,sum]

#print axioms c30rMeasuredKillingSplitDeterminesItsAcceleration
end
end EMClassification.Tod4
