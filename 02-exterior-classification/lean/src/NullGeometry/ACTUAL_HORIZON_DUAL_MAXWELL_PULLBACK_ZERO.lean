import TOD6_ACTUAL_HORIZON_DUAL_PULLBACK_ZERO_OF_STRESS
import TOD4_ACTUAL_DUAL_STRESS_INVARIANCE_R2
import TOD4_ACTUAL_DUAL_JETS_R5

open Set Filter Function
open scoped Topology Manifold BigOperators Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
open Tod4
variable (H : ClassificationInput (M:=M) (S:=S))

theorem actual_horizon_dualMaxwell_pullback_zero
    {D : Set M} (o : ActualOrientationOn D)
    (p : M) {z : SpaceTimeModel} (hz : z ∈ (extChartAt STModel p).target)
    (k X Y t : SpaceTimeModel)
    (hG : IsUnit (coordTensor H.g p z).det)
    (hS : LightScreen (chartB (coordTensor H.g p) z) k X Y)
    (hT : chartB (coordTensor H.g p) z k t ≠ 0)
    (hNull : chartB (coordTensor H.g p) z k k = 0)
    (hRic : (fun i => k i) ⬝ᵥ (Matrix.of (ricci (coordTensor H.g p) z) *ᵥ fun j => k j) = 0)
    (hD : (extChartAt STModel p).symm z ∈ D) :
    ∀ v, chartB (coordTensor H.g p) z k v = 0 →
      chartB (coordTensor (actualOrientedDual o H.g H.F) p) z k v = 0 := by
  apply H.actual_horizon_dualMaxwell_pullback_zero_of_stress o p hz k X Y t hG hS hT hNull hRic
  funext i j
  exact actualOrientedMaxwellDual_stress o H.g H.F H.lorentz H.F_alt p z hz hD i j

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_dualMaxwell_pullback_zero
