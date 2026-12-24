import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PRESSURE_TRUE_SLOPE_SYMBOL_R3
import TOD4_GRAPH_ACTUAL_OUTER_NATIVE_PRESSURE_UNIFORM_SMALL_SLOPE_ROOM_R2

open Set Filter Function Matrix
open scoped Topology Matrix BigOperators
namespace EMClassification.Tod4
noncomputable section

/-- The true pressure matrix has the physical ellipticity lower
bound on the full chosen small slope room. This is uniform
before selecting the actual height; no graph Hessian enters. -/
theorem actualOuter_native_annular_pressure_symbol_pays_uniform_ellipticity
    (γ : Matrix Ix3 Ix3 ℝ) (Λ σ m₀ ℓ : ℝ) (θ p : Ix3→ℝ)
    (Λ0 : 0<Λ) (σ0 : 0<σ) (m0 : 0<m₀) (ell0 : 0<ℓ)
    (mL : m₀≤Real.sqrt γ.det*σ)
    (sym : ∀ i j,γ⁻¹ i j=γ⁻¹ j i)
    (sameRoom : 0<1-actualOuterNativePressureNormSquare γ Λ σ θ p ∧
      1-actualOuterNativePressureNormSquare γ Λ σ θ p≤1)
    (ell : ∀ v : SpaceModel,ℓ*‖v‖^2≤(fun i=>v i) ⬝ᵥ (γ⁻¹ *ᵥ (fun i=>v i))) :
    ∀ v : SpaceModel, ∃ d,
      HasDerivAt (fun t : ℝ=>(fun i=>v i) ⬝ᵥ
        (fun i=>actualOuterNativePressureRow γ Λ σ θ (p+t • (fun j=>v j)) i)) d 0 ∧
      m₀*ℓ*‖v‖^2≤d := by
  intro v
  let e : Ix3→ℝ := fun i=>v i
  let q := e ⬝ᵥ (γ⁻¹ *ᵥ (p+θ))
  let n := e ⬝ᵥ (γ⁻¹ *ᵥ e)
  let k := Λ^2*σ^2
  let P := 1-actualOuterNativePressureNormSquare γ Λ σ θ p
  let d := Real.sqrt γ.det*σ/Real.sqrt P*(n+k*q^2/P)
  have S := actualOuter_native_pressure_same_slope_symbol γ Λ σ θ p e Λ0 σ0 sym sameRoom.1
  refine ⟨d,S,?_⟩
  have rp : 0<Real.sqrt P := Real.sqrt_pos.mpr sameRoom.1
  have r1 : Real.sqrt P≤1 := (Real.sqrt_le_sqrt sameRoom.2).trans_eq Real.sqrt_one
  have M : m₀≤Real.sqrt γ.det*σ/Real.sqrt P := by
    apply (le_div_iff₀ rp).mpr
    exact (mul_le_of_le_one_right m0.le r1).trans mL
  have k0 : 0≤k := by dsimp only [k]; positivity
  have q0 : 0≤k*q^2/P := div_nonneg (mul_nonneg k0 (sq_nonneg _)) sameRoom.1.le
  have Q : ℓ*‖v‖^2≤n+k*q^2/P := (ell v).trans (le_add_of_nonneg_right q0)
  have v0 : 0≤ℓ*‖v‖^2 := mul_nonneg ell0.le (sq_nonneg _)
  exact (show m₀*ℓ*‖v‖^2=m₀*(ℓ*‖v‖^2) by ring) ▸
    (mul_le_mul M Q v0 (m0.le.trans M))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_native_annular_pressure_symbol_pays_uniform_ellipticity