import integration_tod3.SpinLichnerowiczJet
import integration_tod3.SpinEnergyScalarCancel
import Mathlib.Tactic.FieldSimp

/-! Original C30R L4890–4928. Exact smooth spin-energy identity in
a normal frame, with the genuine regularized fourth root and all
mixed/electric signs. Global integration and seam/outer flux are
separate geometric work. -/
namespace EMClassification.Tod3.SpinClifford

open scoped BigOperators
open EMClassification.Tod3.SpinRegularization EMClassification.SpinEnergy

noncomputable section

def regularizedDefectSq (θ : Tangent) (z : Spin) (dz : Fin 3→Spin) : ℝ :=
  ∑ i,sqSpin (dz i-energyCorrection θ z i)

theorem spin_norm_sq_sub_exact (z w : Spin) :
    sqSpin (z-w)=sqSpin z+sqSpin w-2*hRe z w := by
  simp [sqSpin,hRe,Pi.sub_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem original_Clifford_defect_sq (θ : Tangent) (z : Spin) (dz : Fin 3→Spin) :
    regularizedDefectSq θ z dz =
      gradSquaredAt dz+6*sqSpin z*dot θ θ-3*dot θ (normJet z dz)-2*dot θ (diracCurrent z dz) := by
  unfold regularizedDefectSq
  simp only [spin_norm_sq_sub_exact,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [energy_clifford_square,energy_clifford_cross]
  unfold gradSquaredAt
  ring

theorem actual_regularizer_energy_local (z : Spin) (dz : Fin 3→Spin) (N : SecondSpinJet)
    (τ : ℝ) (θ dτ : Tangent) (t : 0<τ) (k₀₁ k₀₂ k₁₂ : ℝ)
    (h₀₁ : N 0 1-N 1 0=(-(k₀₁ : ℂ)/2) • cl 0 (cl 1 z))
    (h₀₂ : N 0 2-N 2 0=(-(k₀₂ : ℂ)/2) • cl 0 (cl 2 z))
    (h₁₂ : N 1 2-N 2 1=(-(k₁₂ : ℂ)/2) • cl 1 (cl 2 z))
    (chain : normJet z dz=(4*(f (sqSpin z) τ)^4) • θ-(2*τ) • dτ) :
    let f₀ := f (sqSpin z) τ
    let a := 1/f₀^2
    let R₂ := k₀₁+k₀₂+k₁₂
    let W := normJet z dz+(2:ℝ) • diracCurrent z dz
    4*f₀^2*dot θ θ+R₂*f₀^2+
      a*(2*regularizedDefectSq θ z dz+(4/3)*dot (dτ-(3*τ) • θ) (dτ-(3*τ) • θ)) =
      a*(2*sqSpin (diracJet dz)+(4/3)*dot dτ dτ+R₂*τ^2)+
      a*(lapNormAt z dz N+2*divCurrentAt z dz N-2*dot θ W) := by
  dsimp only
  let U := sqSpin z
  let F := f U τ
  let R₂ := k₀₁+k₀₂+k₁₂
  let k := regularizedDefectSq θ z dz
  let V := dot θ θ
  let L := dot θ dτ
  let Q := dot θ (normJet z dz)
  let B := dot θ (diracCurrent z dz)
  have u0 : 0≤U := by
    dsimp [U,sqSpin,hRe]
    nlinarith only [sq_nonneg (z 0).re,sq_nonneg (z 0).im,sq_nonneg (z 1).re,sq_nonneg (z 1).im]
  have hF : F^4=U+τ^2 := source_f_fourth u0
  have fp : 0<F := source_f_positive u0 t
  have q : Q=4*F^4*V-2*τ*L := by
    dsimp [Q,F,U,V,L]
    rw [chain]
    simp [dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have c := smooth_spin_energy_scalar_cancel hF q
  have j := original_Clifford_defect_sq θ z dz
  have div_jet := actual_normal_frame_Einstein_spin_current z dz N k₀₁ k₀₂ k₁₂ h₀₁ h₀₂ h₁₂
  have rr : dot (dτ-(3*τ) • θ) (dτ-(3*τ) • θ) = dot dτ dτ-6*τ*L+9*τ^2*V := by
    dsimp [V,L]
    simp [dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have b : dot θ (normJet z dz+(2:ℝ) • diracCurrent z dz)=Q+2*B := by
    dsimp [Q,B]
    simp [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  change 4*F^2*V+R₂*F^2+(1/F^2)*(2*k+(4/3)*dot (dτ-(3*τ) • θ) (dτ-(3*τ) • θ)) =
    (1/F^2)*(2*sqSpin (diracJet dz)+(4/3)*dot dτ dτ+R₂*τ^2)+
    (1/F^2)*(lapNormAt z dz N+2*divCurrentAt z dz N-2*dot θ (normJet z dz+ (2:ℝ) • diracCurrent z dz))
  change k=gradSquaredAt dz+6*U*V-3*Q-2*B at j
  change R₂*U=2*(sqSpin (diracJet dz)-gradSquaredAt dz)+lapNormAt z dz N+2*divCurrentAt z dz N at div_jet
  have hRU := congrArg (fun x : ℝ => R₂*x) hF
  rw [rr,b,j]
  field_simp [fp.ne']
  nlinarith only [div_jet,hRU,c]

#print axioms original_Clifford_defect_sq
#print axioms actual_regularizer_energy_local

end
end EMClassification.Tod3.SpinClifford
