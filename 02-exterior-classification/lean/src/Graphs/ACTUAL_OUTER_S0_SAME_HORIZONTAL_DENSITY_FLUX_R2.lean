import TOD4_GRAPH_ACTUAL_OUTER_S0_SAME_REGISTERED_LAPSE_R6
import TOD4_GRAPH_ACTUAL_OUTER_ORIGINAL_HARMONIC_SHIFT_SAME_SLICE_R3
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open Set Filter Function Matrix
open scoped Topology BigOperators Matrix
namespace EMClassification.Tod4
noncomputable section

theorem actualOuter_same_horizontal_rank_one_determinant
    (h G : Matrix Ix3 Ix3 ℝ) (v V : Ix3→ℝ)
    (H : ∀ i j,h i j=G i j-V i*V j) (R : G *ᵥ v=V) :
    h.det=G.det*(1-V ⬝ᵥ v) := by
  let C := Matrix.replicateCol PUnit.{1} (fun i=>-v i)
  let L := Matrix.replicateRow PUnit.{1} V
  have B : h=G*(1+C*L) := by
    rw [mul_add,mul_one,←Matrix.mul_assoc]
    ext i j
    rw [H,Matrix.add_apply]
    have Q : (G*C) i PUnit.unit=-V i := by
      have J := congrFun R i
      simp only [C,Matrix.mul_apply,Matrix.replicateCol_apply,mul_neg,Finset.sum_neg_distrib]
      exact congrArg Neg.neg J
    simp only [Matrix.mul_apply,Finset.univ_unique,Finset.sum_singleton,L,
      Matrix.replicateRow_apply,Q,neg_mul,sub_eq_add_neg]
  rw [B,Matrix.det_mul,Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  rw [dotProduct,show V ⬝ᵥ v = ∑ i : Ix3,V i*v i from rfl]
  simp [mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem actualOuter_same_orbit_conformal_volume_density
    (G γ : Matrix Ix3 Ix3 ℝ) (Λ : ℝ) (Λ0 : 0<Λ)
    (Scale : G=(Λ^2)⁻¹ • γ) :
    Real.sqrt G.det=(Λ^3)⁻¹*Real.sqrt γ.det := by
  rw [Scale,Matrix.det_smul,Fintype.card_fin]
  have E : ((Λ^2)⁻¹)^3=((Λ^3)⁻¹)^2 := by
    simp only [inv_pow,←pow_mul]
  rw [E,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr (pow_nonneg Λ0.le _))]

/-- The same horizontal graph's physical divergence uses the
exact native orbit density and the same radial ζ(dp+θ).
It holds before any exterior asymptotic estimate. -/
theorem actualOuter_same_horizontal_flux_is_native_orbit_weighted_gradient
    (h G γ : Matrix Ix3 Ix3 ℝ) (p V v X : Ix3→ℝ)
    (Λ σ : ℝ) (Λ0 : 0<Λ) (G0 : 0<G.det) (γ0 : IsUnit γ.det)
    (Scale : G=(Λ^2)⁻¹ • γ) (Slope : V=σ • p)
    (H : ∀ i j,h i j=G i j-V i*V j) (R : G *ᵥ v=V)
    (press : 0<1-V ⬝ᵥ v)
    (shift : X=(-(Λ*(Real.sqrt (1-V ⬝ᵥ v))⁻¹^2)) • v) :
    ∀ i : Ix3,Real.sqrt h.det*X i=
      -(Real.sqrt γ.det*(σ/Real.sqrt (1-V ⬝ᵥ v))*(γ⁻¹ *ᵥ p) i) := by
  let k := Real.sqrt (1-V ⬝ᵥ v)
  have k0 : 0<k := Real.sqrt_pos.mpr press
  have b : γ *ᵥ v=(Λ^2*σ) • p := by
    rw [Scale,Matrix.smul_mulVec,Slope] at R
    have J := congrArg (fun x : Ix3→ℝ=>Λ^2 • x) R
    rw [smul_smul,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ Λ0.ne'),one_smul] at J
    exact J
  have vb : v=(Λ^2*σ) • (γ⁻¹ *ᵥ p) := by
    have J := congrArg (fun w=>γ⁻¹ *ᵥ w) b
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ γ0,Matrix.one_mulVec,Matrix.mulVec_smul] at J
    exact J
  have vol : Real.sqrt h.det=(Λ^3)⁻¹*Real.sqrt γ.det*k := by
    rw [actualOuter_same_horizontal_rank_one_determinant h G v V H R,Real.sqrt_mul G0.le,
      actualOuter_same_orbit_conformal_volume_density G γ Λ Λ0 Scale]
  intro i
  have SX : X=(-(Λ*k⁻¹^2)) • v := shift
  have Xi : X i=(-(Λ*k⁻¹^2))*(Λ^2*σ)*(γ⁻¹ *ᵥ p) i := by
    rw [SX]
    change (-(Λ*k⁻¹^2))*v i=_
    have Vb : v i=(Λ^2*σ)*(γ⁻¹ *ᵥ p) i := congrFun vb i
    rw [Vb]
    ring
  rw [vol,Xi]
  change _ = -(Real.sqrt γ.det*(σ/k)*(γ⁻¹ *ᵥ p) i)
  calc
    _ = -(Real.sqrt γ.det*σ*(γ⁻¹ *ᵥ p) i*(((Λ^3)⁻¹)*(Λ^3))*(k*k⁻¹)*k⁻¹) := by ring
    _ = _ := by
      rw [inv_mul_cancel₀ (pow_ne_zero _ Λ0.ne'),mul_inv_cancel₀ k0.ne',div_eq_mul_inv]
      ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_same_horizontal_rank_one_determinant
#print axioms EMClassification.Tod4.actualOuter_same_orbit_conformal_volume_density
#print axioms EMClassification.Tod4.actualOuter_same_horizontal_flux_is_native_orbit_weighted_gradient