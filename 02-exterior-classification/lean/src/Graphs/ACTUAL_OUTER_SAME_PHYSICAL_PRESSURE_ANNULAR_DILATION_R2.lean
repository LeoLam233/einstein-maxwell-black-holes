import TOD4_GRAPH_ACTUAL_OUTER_S0_SAME_MAXIMAL_FLUX_TO_ORBIT_PDE_R4
import integration_tod3.RestActualAnnularCenteredSchauder

open Set Filter Function Matrix
open EMClassification.Tod3.RestHarmonic EMClassification.Tod3.SpinWeak
open scoped Topology Matrix ContDiff
namespace EMClassification.Tod4
noncomputable section

def actualOuterNativePressureNormSquare
    (γ : Matrix Ix3 Ix3 ℝ) (Λ σ : ℝ) (θ p : Ix3→ℝ) : ℝ :=
  Λ^2*σ^2*((p+θ) ⬝ᵥ (γ⁻¹ *ᵥ (p+θ)))

def actualOuterNativePressureRow
    (γ : Matrix Ix3 Ix3 ℝ) (Λ σ : ℝ) (θ p : Ix3→ℝ) (i : Ix3) : ℝ :=
  Real.sqrt γ.det*(σ/Real.sqrt (1-actualOuterNativePressureNormSquare γ Λ σ θ p))*
    (γ⁻¹ *ᵥ (p+θ)) i

/-- At every slope, not only on the solution, the written
annular pressure is the original pressure with the entire
covector scaled by ρ. The true G norm remains unchanged, and
the densitized row picks up exactly the single factor ρ. -/
theorem actualOuter_same_pressure_regular_annular_scale
    (γ : Matrix Ix3 Ix3 ℝ) (Λ σ ρ : ℝ) (ρ0 : ρ≠0)
    (θ p : Ix3→ℝ) :
    actualOuterNativePressureNormSquare γ (Λ/ρ) σ (ρ • θ) (ρ • p)=
      actualOuterNativePressureNormSquare γ Λ σ θ p ∧
    ∀ i, actualOuterNativePressureRow γ (Λ/ρ) σ (ρ • θ) (ρ • p) i=
      ρ*actualOuterNativePressureRow γ Λ σ θ p i := by
  have q : actualOuterNativePressureNormSquare γ (Λ/ρ) σ (ρ • θ) (ρ • p)=
      actualOuterNativePressureNormSquare γ Λ σ θ p := by
    unfold actualOuterNativePressureNormSquare
    rw [←smul_add,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
    simp only [smul_eq_mul]
    field_simp [ρ0]
  refine ⟨q,fun i=>?_⟩
  unfold actualOuterNativePressureRow
  rw [q,←smul_add,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
  ring

/-- The differential slots of the same centered height are
exactly the ρ-scaled slots used in the physical pressure.
This formula remains true with no decay assumptions. -/
theorem actualOuter_same_pressure_scaled_native_height_row
    (γ : SpatialCov2) (Λ σ u : SpaceModel→ℝ) (θ : SpaceModel→Ix3→ℝ)
    (z y : SpaceModel) (ρ : ℝ) (ρ0 : ρ≠0)
    (S : DifferentiableAt ℝ u (restScaledAnnularMap z ρ y)) :
    let x := restScaledAnnularMap z ρ y
    let u' := restScaledAnnularCentered u z ρ
    ∀ i,actualOuterNativePressureRow (γ x) (Λ x/ρ) (σ x) (ρ • θ x)
      (fun j=>normCutSpatialPartial u' y j) i=
      ρ*actualOuterNativePressureRow (γ x) (Λ x) (σ x) (θ x)
        (fun j=>normCutSpatialPartial u x j) i := by
  intro x u' i
  have eq : (fun j=>normCutSpatialPartial u' y j)=ρ • (fun j=>normCutSpatialPartial u x j) := by
    funext j
    change graphDir (endUnitAxis j) u' y=ρ*graphDir (endUnitAxis j) u x
    exact rest_actual_scaled_annular_direction u z y (endUnitAxis j) ρ S
  rw [eq]
  exact (actualOuter_same_pressure_regular_annular_scale (γ x) (Λ x) (σ x) ρ ρ0
    (θ x) (fun j=>normCutSpatialPartial u x j)).2 i

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_pressure_regular_annular_scale
#print axioms EMClassification.Tod4.actualOuter_same_pressure_scaled_native_height_row