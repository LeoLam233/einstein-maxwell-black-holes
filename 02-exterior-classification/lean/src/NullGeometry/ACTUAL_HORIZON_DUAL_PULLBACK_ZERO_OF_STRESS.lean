import TOD6_ACTUAL_HORIZON_MAXWELL_PULLBACK_ZERO_R3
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

/-- Local Hodge orientation may be chosen on any physical neighborhood
of the horizon point. The zero statement is independent of that choice.
This consumer uses only equality of same-physical-field stress at that
point, to be discharged by the actual duality identity. -/
theorem actual_horizon_dualMaxwell_pullback_zero_of_stress
    {D : Set M} (o : ActualOrientationOn D)
    (p : M) {z : SpaceTimeModel} (hz : z ∈ (extChartAt STModel p).target)
    (k X Y t : SpaceTimeModel)
    (hG : IsUnit (coordTensor H.g p z).det)
    (hS : LightScreen (chartB (coordTensor H.g p) z) k X Y)
    (hT : chartB (coordTensor H.g p) z k t ≠ 0)
    (hNull : chartB (coordTensor H.g p) z k k = 0)
    (hRic : (fun i => k i) ⬝ᵥ (Matrix.of (ricci (coordTensor H.g p) z) *ᵥ fun j => k j) = 0)
    (hStress : emStress (coordTensor H.g p) (coordTensor (actualOrientedDual o H.g H.F) p) z =
      emStress (coordTensor H.g p) (coordTensor H.F p) z) :
    ∀ v, chartB (coordTensor H.g p) z k v = 0 →
      chartB (coordTensor (actualOrientedDual o H.g H.F) p) z k v = 0 := by
  let G := coordTensor H.g p
  let F := coordTensor H.F p
  let Fd := coordTensor (actualOrientedDual o H.g H.F) p
  let c : Ix4 → ℝ := fun i => k i
  have hAlt : chartB Fd z k k = 0 := by
    rw [chartB_physical]
    exact actualOrientedDual_isAlternating o H.g H.F _ _
  have hRicEq : Matrix.of (ricci G z) = (2:ℝ) • Matrix.of (emStress G F z) := by
    ext i j
    exact (H.equations p z hz).1 i j
  change c ⬝ᵥ (Matrix.of (ricci G z) *ᵥ c) = 0 at hRic
  rw [hRicEq,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] at hRic
  have hZero : c ⬝ᵥ (Matrix.of (emStress G Fd z) *ᵥ c) = 0 := by
    change emStress G Fd z = emStress G F z at hStress
    rw [hStress]
    linarith only [hRic]
  exact horizon_writtenMaxwell_null_pullback_zero G Fd z k X Y t hG hS
    (chartB_symm H.g H.lorentz p z) hT hNull hAlt hZero

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_dualMaxwell_pullback_zero_of_stress
