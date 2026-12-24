import integration_tod3.RecoveryActualConformalUnitSpinFromSameLimit
import integration_tod3.SpinActualPhysicalTransitionChain

/-! The conformal metric used for the developing map is made from the
one scalar on the physical manifold. Its determinant, chart smoothness
and original nonlinear metric pullback are all derived, not supplied. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {B : Type*} [TopologicalSpace B]

def actualRecoveryPhysicalConformalAtlas (A : ActualSpatialMetricAtlas B) (u : B→ℝ)
    (U : ∀ p,ContDiffOn ℝ ∞ (u ∘ (A.chart p).symm) (A.chart p).target) :
    ActualSpatialMetricAtlas B where
  chart := A.chart
  memSource := A.memSource
  metric := fun p=>nativeSpinConformalMetric (A.metric p) (fun y=>Real.exp (u ((A.chart p).symm y)))
  metricPositive := by
    intro p z hz
    change 0<((Real.exp (u ((A.chart p).symm z)))^2 • A.metric p z).det
    rw [Matrix.det_smul]
    exact mul_pos (pow_pos (sq_pos_of_pos (Real.exp_pos _)) _) (A.metricPositive p z hz)
  metricSmooth := by
    intro p i j
    exact ((Real.contDiff_exp.comp_contDiffOn (U p)).pow 2).mul (A.metricSmooth p i j)
  transitionDiff := A.transitionDiff
  metricTransition := by
    intro p q x hx
    let z := A.chart p x
    let w := A.chart q x
    let T := A.transition p q
    let J := actualSpatialTransferMatrix (fderiv ℝ T z)
    have old := A.metricTransition p q x hx
    have tw : T z=w := A.transition_reads hx.1
    change A.metric p z=J.transpose*A.metric q (T z)*J at old
    rw [tw] at old
    change (Real.exp (u ((A.chart p).symm z)))^2 • A.metric p z=
      J.transpose*((Real.exp (u ((A.chart q).symm (T z))))^2 • A.metric q (T z))*J
    rw [tw,(A.chart p).left_inv hx.1,(A.chart q).left_inv hx.2,Matrix.mul_smul,Matrix.smul_mul,←old]

theorem actual_recovery_physical_conformal_atlas_has_same_registered_metric
    (A : ActualSpatialMetricAtlas B) (u : B→ℝ)
    (U : ∀ p,ContDiffOn ℝ ∞ (u ∘ (A.chart p).symm) (A.chart p).target)
    (p : B) (z : SpaceModel) :
    (actualRecoveryPhysicalConformalAtlas A u U).metric p z=
      (Real.exp (u ((A.chart p).symm z)))^2 • A.metric p z := rfl

def actualRecoveryReindexOriginalMetricAtlas (A : ActualSpatialMetricAtlas B)
    (σ : B→B) (cover : ∀ x,x∈(A.chart (σ x)).source) : ActualSpatialMetricAtlas B where
  chart := fun p=>A.chart (σ p)
  memSource := cover
  metric := fun p=>A.metric (σ p)
  metricPositive := fun p=>A.metricPositive (σ p)
  metricSmooth := fun p=>A.metricSmooth (σ p)
  transitionDiff := fun p q=>A.transitionDiff (σ p) (σ q)
  metricTransition := fun p q=>A.metricTransition (σ p) (σ q)

#print axioms actualRecoveryPhysicalConformalAtlas
#print axioms actual_recovery_physical_conformal_atlas_has_same_registered_metric
#print axioms actualRecoveryReindexOriginalMetricAtlas
end
end EMClassification.Tod3.Recovery
