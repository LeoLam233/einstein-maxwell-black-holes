import TOD2_REALIZATION_KN_ORIGINAL_ORIENTED_COFRAME_R4
import TOD2_REALIZATION_KN_OFFSHELL_ORIGINAL_ORIENTED_SELF_DUAL_R3
import TOD2_REALIZATION_KN_OFFSHELL_POSITIVE_CHART_PENCIL_VALUE_R7

/-! The Poincaré-made original pencil and the Hodge-normalized
Lorentz coframe are the same physical tensor. Both pairs of square
roots multiply to one, including at arbitrarily large r off axis. -/
namespace EMClassification.KNConverse
open Set Tod4
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open scoped BigOperators
noncomputable section
set_option autoImplicit false
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℝ

private theorem seed_sqrt_quotient_pair (x y:ℝ) (hx:0<x) (hy:0<y) :
    Real.sqrt (x/y)*Real.sqrt (y/x)=1 := by
  rw [←Real.sqrt_mul (div_nonneg hx.le hy.le)]
  have h : (x/y)*(y/x)=1 := by field_simp
  rw [h,Real.sqrt_one]

theorem kn_original_actual_coframe_area_pairs
    (a r s d sig:ℝ) (s0:0<s) (d0:0<d) (g0:0<sig) :
    let J := knOrientedPhysicalCoframe (r^2+a^2) a s d sig
    let N := knOrientedPhaseCoframe (r^2+a^2) a s
    J.transpose*originalKNRadialUnitTwo*J=N.transpose*originalKNRadialUnitTwo*N ∧
    J.transpose*originalKNAngularUnitTwo*J=N.transpose*originalKNAngularUnitTwo*N := by
  let v : Fin 4→ℝ := ![Real.sqrt (d/sig),Real.sqrt (sig/d),Real.sqrt (sig/s),Real.sqrt (s/sig)]
  let C : Mat := Matrix.diagonal v
  let N := knOrientedPhaseCoframe (r^2+a^2) a s
  have p : v 0*v 1=1 := seed_sqrt_quotient_pair d sig d0 g0
  have q : v 2*v 3=1 := seed_sqrt_quotient_pair sig s g0 s0
  have step (P:Mat) (h:C.transpose*P*C=P) :
      (C*N).transpose*P*(C*N)=N.transpose*P*N := by
    rw [Matrix.transpose_mul]
    calc
      _=N.transpose*(C.transpose*P*C)*N := by noncomm_ring
      _=_ := by rw [h]
  have calc₁ (P:Mat) (i j:Fin 4) :
      (C.transpose*P*C) i j=v i*P i j*v j := by
    unfold C
    rw [show (Matrix.diagonal v).transpose=Matrix.diagonal v from by
      ext i j
      by_cases h:i=j
      · subst j; rfl
      · simp [h,Ne.symm h]]
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal]
  constructor
  · apply step
    ext i j
    rw [calc₁]
    fin_cases i <;> fin_cases j <;>
      simp [originalKNRadialUnitTwo,orthoEM2,neg_mul,p,mul_comm (v 1) (v 0)]
  · apply step
    ext i j
    rw [calc₁]
    fin_cases i <;> fin_cases j <;>
      simp [originalKNAngularUnitTwo,orthoEM2,neg_mul,q,mul_comm (v 3) (v 2)]

theorem kn_original_actual_pencil_equals_scaled_coframe_forms
    (a r s d sig x:ℝ) (S:s=1-x^2) (s0:0<s) (d0:0<d) (g0:0<sig)
    (i j:Fin 4) :
    let J := knOrientedPhysicalCoframe (r^2+a^2) a s d sig
    complexPhysicalPair (J.transpose*originalKNRadialUnitTwo*J)
      (J.transpose*originalKNAngularUnitTwo*J) i j =
      knWedge (knCot 1) (knEta a x) i j+
        Complex.I*knWedge (knCot 2) (knXi r a) i j := by
  obtain ⟨R,Q⟩ := kn_original_actual_coframe_area_pairs a r s d sig s0 d0 g0
  dsimp only
  rw [R,Q,S]
  simp only [complexPhysicalPair,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [knWedge,knCot,knEta,knXi,
      knOrientedPhaseCoframe,originalKNRadialUnitTwo,originalKNAngularUnitTwo,orthoEM2]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_original_actual_coframe_area_pairs
#print axioms EMClassification.KNConverse.kn_original_actual_pencil_equals_scaled_coframe_forms
