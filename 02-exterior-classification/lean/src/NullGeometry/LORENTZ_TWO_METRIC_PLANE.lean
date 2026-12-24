import LORENTZ_BOOST_PLANE
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module

open Set Function
namespace EMClassification.LorentzBoost
noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Read the exact nontrivial boost plane of an arbitrary Lorentz
isometry from a unit timelike axis and its image/inverse image.
The spacelike unit axes are constructed, not postulated. -/
theorem plane_of_isometry_between
    (B C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hSymB : ∀ x y, B x y = B y x) (hSymC : ∀ x y, C x y = C y x)
    (A : E ≃ₗ[ℝ] E) (hA : ∀ x y, C (A x) (A y) = B x y)
    (e e' : E) (he : B e e = -1) (he' : C e' e' = -1)
    (hγ : 1 < -C e' (A e)) :
    let γ := -C e' (A e)
    let σ := Real.sqrt (γ^2-1)
    ∃ m n : E, B e m = 0 ∧ C e' n = 0 ∧ B m m = 1 ∧ C n n = 1 ∧
      A e = γ • e' + σ • n ∧ A m = σ • e' + γ • n := by
  let γ := -C e' (A e)
  let σ := Real.sqrt (γ^2-1)
  have hγ' : 1 < γ := hγ
  have hPos : 0 < γ^2-1 := by nlinarith only [hγ',sq_nonneg (γ-1)]
  have hσ : 0 < σ := Real.sqrt_pos.mpr hPos
  have hSq : σ^2 = γ^2-1 := Real.sq_sqrt hPos.le
  have hMul : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ.ne'
  let m := σ⁻¹ • (γ • e - A.symm e')
  let n := σ⁻¹ • (A e - γ • e')
  have hT : C e' (A e) = -γ := (neg_neg _).symm
  have hInv : B e (A.symm e') = -γ := by
    have h := hA e (A.symm e')
    rw [A.apply_symm_apply,hSymC (A e) e',hT] at h
    exact h.symm
  have hSelf : C (A e) (A e) = -1 := (hA e e).trans he
  have hSelfInv : B (A.symm e') (A.symm e') = -1 := by
    have h := hA (A.symm e') (A.symm e')
    rw [A.apply_symm_apply,he'] at h
    exact h.symm
  have hn : A e = γ • e' + σ • n := by
    rw [show σ • n = A e - γ • e' by rw [show n = _ from rfl,smul_smul,hMul,one_smul]]
    abel
  refine ⟨m,n,?_,?_,?_,?_,hn,?_⟩
  · change B e (σ⁻¹ • (γ • e - A.symm e')) = 0
    simp only [map_smul,map_sub,smul_eq_mul,he,hInv]
    ring
  · change C e' (σ⁻¹ • (A e - γ • e')) = 0
    simp only [map_smul,map_sub,smul_eq_mul,he',hT]
    ring
  · change B (σ⁻¹ • (γ • e - A.symm e')) (σ⁻¹ • (γ • e - A.symm e')) = 1
    simp only [map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,
      he,hInv,hSelfInv,hSymB (A.symm e') e]
    field_simp [hσ.ne']
    nlinarith only [hSq]
  · change C (σ⁻¹ • (A e - γ • e')) (σ⁻¹ • (A e - γ • e')) = 1
    simp only [map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,
      he',hT,hSelf,hSymC (A e) e']
    field_simp [hσ.ne']
    nlinarith only [hSq]
  · have hAm : A m = σ⁻¹ • (γ • A e-e') := by
      change A (σ⁻¹ • (γ • e-A.symm e')) = _
      rw [map_smul,map_sub,map_smul,A.apply_symm_apply]
    have hσe : σ⁻¹ * (γ*γ-1) = σ := by
      have hh : γ*γ-1 = σ*σ := by nlinarith only [hSq]
      rw [hh,← mul_assoc,inv_mul_cancel₀ hσ.ne',one_mul]
    have hSig : σ⁻¹ * (γ * σ) = γ := by field_simp [hσ.ne']
    change A m = σ • e' + γ • n
    rw [hAm,hn]
    calc
      _ = (σ⁻¹ * (γ*γ-1)) • e' + (σ⁻¹ * (γ*σ)) • n := by module
      _ = _ := by rw [hσe,hSig]

end
end EMClassification.LorentzBoost
#print axioms EMClassification.LorentzBoost.plane_of_isometry_between
