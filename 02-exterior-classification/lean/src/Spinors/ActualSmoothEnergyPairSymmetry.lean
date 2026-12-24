import integration_tod3.SpinSmoothEnergyActual
import integration_tod3.SpinActualLichnerowiczPairSymmetry

/-! Original C30R L4890–4928 using the same complex spinor energy
and the already established genuine pair-symmetric Riemann
contraction, without an extra Ricci-diagonal frame assumption. -/
namespace EMClassification.Tod3.SpinClifford
open scoped BigOperators
open EMClassification.Tod3.SpinRegularization EMClassification.SpinEnergy
noncomputable section

theorem actual_regularizer_energy_pair_symmetric (z : Spin) (dz : Fin 3→Spin) (N : SecondSpinJet)
    (τ : ℝ) (θ dτ : Tangent) (t : 0<τ) (R : Fin 3→Fin 3→ℝ)
    (sym : ∀ i j,R i j=R j i)
    (h₀₁ : N 0 1-N 1 0=writtenSpinConnection (R 0) z)
    (h₀₂ : N 0 2-N 2 0=writtenSpinConnection (R 1) z)
    (h₁₂ : N 1 2-N 2 1=writtenSpinConnection (R 2) z)
    (chain : normJet z dz=(4*(f (sqSpin z) τ)^4) • θ-(2*τ) • dτ) :
    let f₀ := f (sqSpin z) τ
    let a := 1/f₀^2
    let R₂ := -(R 0 0+R 1 1+R 2 2)
    let W := normJet z dz+(2:ℝ) • diracCurrent z dz
    4*f₀^2*dot θ θ+R₂*f₀^2+
      a*(2*regularizedDefectSq θ z dz+(4/3)*dot (dτ-(3*τ) • θ) (dτ-(3*τ) • θ)) =
      a*(2*sqSpin (diracJet dz)+(4/3)*dot dτ dτ+R₂*τ^2)+
      a*(lapNormAt z dz N+2*divCurrentAt z dz N-2*dot θ W) := by
  dsimp only
  let U := sqSpin z
  let F := f U τ
  let R₂ := -(R 0 0+R 1 1+R 2 2)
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
  have div_jet := actual_spin_normal_frame_scalar_current_pair_symmetric z dz N R sym h₀₁ h₀₂ h₁₂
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

#print axioms actual_regularizer_energy_pair_symmetric
end
end EMClassification.Tod3.SpinClifford
