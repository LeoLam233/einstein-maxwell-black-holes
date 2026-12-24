import TOD6_HORIZON_MAXWELL_NULL_PULLBACK_ZERO_R3
import MODEL_FOUNDATION_R3

open Matrix Set Function
open scoped BigOperators Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Once null Ricci vanishes in the physical graph screen, the
original coupled Einstein equation gives the true Maxwell
contraction zero along every tangent of that sheet. -/
theorem actual_horizon_Maxwell_pullback_zero (p : M) {z : SpaceTimeModel}
    (hz : z ∈ (extChartAt STModel p).target)
    (k X Y t : SpaceTimeModel)
    (hG : IsUnit (coordTensor H.g p z).det)
    (hS : LightScreen (chartB (coordTensor H.g p) z) k X Y)
    (hT : chartB (coordTensor H.g p) z k t ≠ 0)
    (hNull : chartB (coordTensor H.g p) z k k = 0)
    (hRic : (fun i => k i) ⬝ᵥ (Matrix.of (ricci (coordTensor H.g p) z) *ᵥ fun j => k j) = 0) :
    ∀ v, chartB (coordTensor H.g p) z k v = 0 → chartB (coordTensor H.F p) z k v = 0 := by
  let G := coordTensor H.g p
  let F := coordTensor H.F p
  let c : Ix4 → ℝ := fun i => k i
  have hAlt : chartB F z k k = 0 := by
    rw [chartB_physical]
    exact H.F_alt _ _
  have hRicEq : Matrix.of (ricci G z) = (2:ℝ) • Matrix.of (emStress G F z) := by
    ext i j
    exact (H.equations p z hz).1 i j
  change c ⬝ᵥ (Matrix.of (ricci G z) *ᵥ c) = 0 at hRic
  rw [hRicEq,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] at hRic
  have hZero : c ⬝ᵥ (Matrix.of (emStress G F z) *ᵥ c) = 0 := by linarith only [hRic]
  exact horizon_writtenMaxwell_null_pullback_zero G F z k X Y t hG hS
    (chartB_symm H.g H.lorentz p z) hT hNull hAlt hZero

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_Maxwell_pullback_zero

