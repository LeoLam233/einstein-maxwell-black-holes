import TOD6_ACTUAL_HORIZON_AFFINE_RICCI_MAXWELL
import TOD6_ACTUAL_HORIZON_DUAL_MAXWELL_PULLBACK_ZERO
open Set Filter Function Matrix
open scoped Topology ContDiff Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
open Tod4
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actual_horizon_affine_pullback_dualMaxwell_zero
    {D : Set M} (o : ActualOrientationOn D)
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) {x : SpaceTimeModel}
    (hx : z₀+L x ∈ (extChartAt STModel p).target) (k X Y t : SpaceTimeModel)
    (hD : (extChartAt STModel p).symm (z₀+L x) ∈ D) :
    let z := z₀+L x
    let G' := nullFluxBoxMetric (coordTensor H.g p) z₀ L
    LightScreen (chartB G' x) k X Y → chartB G' x k t ≠ 0 →
    chartB G' x k k = 0 →
    (fun i => k i) ⬝ᵥ (Matrix.of (ricci G' x) *ᵥ fun j => k j) = 0 →
    ∀ v, chartB G' x k v = 0 → chartB (coordTensor (actualOrientedDual o H.g H.F) p) z (L k) (L v) = 0 := by
  dsimp only
  intro hS hT hN hRic v hv
  let G := coordTensor H.g p
  let G' := nullFluxBoxMetric G z₀ L
  let z := z₀+L x
  have hS' : LightScreen (chartB G z) (L k) (L X) (L Y) := by
    constructor <;> rw [← nullFluxBoxMetric_bilinear G z₀ L x]
    exacts [hS.kX,hS.kY,hS.XX,hS.YY,hS.XY]
  have hRic' := (H.actual_horizon_affine_written_null_Ricci p z₀ L hx k).symm.trans hRic
  apply H.actual_horizon_dualMaxwell_pullback_zero o p hx (L k) (L X) (L Y) (L t)
    (isUnit_iff_ne_zero.mpr (actualWritten_lorentz_det_negative H.g H.lorentz p hx).ne)
    hS' (fun he => hT ((nullFluxBoxMetric_bilinear _ _ _ _ _ _).trans he))
    ((nullFluxBoxMetric_bilinear _ _ _ _ _ _).symm.trans hN) hRic' hD (L v)
  exact (nullFluxBoxMetric_bilinear _ _ _ _ _ _).symm.trans hv

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_affine_pullback_dualMaxwell_zero
