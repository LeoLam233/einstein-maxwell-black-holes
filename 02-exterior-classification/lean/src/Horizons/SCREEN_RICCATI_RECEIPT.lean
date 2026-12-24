import TOD6_HORIZON_SCREEN_ZERO_TRACE_GERM_ASSEMBLY
import TOD6_HORIZON_PREGEODESIC_ACCEL_IMMERSION_SLOT
import TOD6_HORIZON_ACTUAL_NULL_SCREEN_RICCATI_R5
import TOD6_HORIZON_NULL_SHAPE_ZERO_ALL_TANGENT

open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

structure HorizonScreenRiccatiReceipt
    (G : Cov2) (k : SpaceTimeModel → SpaceTimeModel) (y U V : SpaceTimeModel) (κ : ℝ) : Prop where
  M : MetricConnectionAt G y
  near : ∀ᶠ z in 𝓝 y, MetricConnectionAt G z
  smoothK : ContDiffAt ℝ (1+1) k y
  screen : LightScreen (chartB G y) (k y) U V
  null : chartB G y (k y) (k y) = 0
  vertical : chartB G y (k y) (eAxis 0) ≠ 0
  acc : chartCovariantVectorSlot G k y (k y) = κ • k y
  selfAdjoint : ∀ u v, chartB G y (chartCovariantVectorSlot G k y u) v =
    chartB G y (chartCovariantVectorSlot G k y v) u
  accSlot : ∀ w, chartB G y (k y) w = 0 →
    chartB G y w (chartCovariantVectorSlot G (fun z => chartCovariantVectorSlot G k z (k z)) y w) =
      κ * chartB G y w (chartCovariantVectorSlot G k y w)
  diffTrace : chartB G y U (normChartNablaTwo G k y (k y) U) +
    chartB G y V (normChartNablaTwo G k y (k y) V) = 0
  traceZero : chartB G y U (chartCovariantVectorSlot G k y U) +
    chartB G y V (chartCovariantVectorSlot G k y V) = 0
  ricciNonnegative : 0 ≤ (fun i => k y i) ⬝ᵥ (Matrix.of (ricci G y) *ᵥ fun j => k y j)

def HorizonScreenShapeZero (G : Cov2) (k : SpaceTimeModel → SpaceTimeModel)
    (y : SpaceTimeModel) : Prop :=
  (∀ u v, chartB G y (k y) u = 0 → chartB G y (k y) v = 0 →
    chartB G y (chartCovariantVectorSlot G k y u) v = 0) ∧
  (fun i => k y i) ⬝ᵥ (Matrix.of (ricci G y) *ᵥ fun j => k y j) = 0

theorem HorizonScreenRiccatiReceipt.shapeZero {G k y U V κ}
    (h : HorizonScreenRiccatiReceipt G k y U V κ) : HorizonScreenShapeZero G k y := by
  obtain ⟨hM,hNear,hk,hFrame,hn,hRef,hA,hSelf,hSlot,hD,hExp,hRic⟩ := h
  have hSum := congrArg₂ (· + ·) (hSlot U hFrame.kX) (hSlot V hFrame.kY)
  rw [← mul_add] at hSum
  have hZ := horizon_actual_null_screen_riccati G k y U V hM hNear hk κ
    hFrame hn hRef hA hSelf hSum hD hExp hRic
  exact ⟨horizon_null_shape_zero_on_entire_tangent (chartB G y) (k y) U V hFrame hM.symm
    hn hRef (chartCovariantVectorSlot G k y).toLinearMap κ hA hSelf hZ.1,hZ.2⟩

end
end EMClassification
#print axioms EMClassification.HorizonScreenRiccatiReceipt.shapeZero
