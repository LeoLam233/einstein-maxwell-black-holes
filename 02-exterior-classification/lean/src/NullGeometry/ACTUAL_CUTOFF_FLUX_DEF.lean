import TOD6_ACTUAL_OPEN_CELL_SIGNED_FLUX_R2
import TOD6_ACTUAL_PARTITION_INTEGRABLE_R2

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The required local finite-time flux identity, for one real
cutoff. One starts with the signed graph integration and obtains
one absolutely integrable original ray integral for each label. -/
def ActualCutoffFluxLabels {R : ℝ} (hR : H.R < R) (x₀ : H.outside) (t : ℝ)
    (a : ℕ → ActualEndUnitSphere) (C : ℕ → Set ActualEndUnitSphere)
    (W : Set M) (w φ : M → ℝ) : Prop :=
  let D := fun n => H.actualBeamBox_openCell (x₀:=x₀) hR t (a n) (C n) W
  let v := fun n => H.actualBeamBox_cutoffCost R t (a n) w φ
  (∀ n, IntegrableOn (v n) (D n)) ∧
    HasSum (fun n => ∫ c in D n, v n c)
      (∫ q in H.spherePast hR t, H.actualNullAreaPartitionDivergence w φ q ∂H.actualLorentzVolume)

theorem actualCutoffFluxLabels_integrable {R : ℝ} {hR : H.R < R}
    {x₀ : H.outside} {t : ℝ} {a : ℕ → ActualEndUnitSphere} {C : ℕ → Set ActualEndUnitSphere}
    {W : Set M} {w φ : M → ℝ} (h : H.ActualCutoffFluxLabels hR x₀ t a C W w φ) (n : ℕ) :
    IntegrableOn (H.actualBeamBox_cutoffCost R t (a n) w φ)
      (H.actualBeamBox_openCell (x₀:=x₀) hR t (a n) (C n) W) := h.1 n

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualCutoffFluxLabels_integrable
