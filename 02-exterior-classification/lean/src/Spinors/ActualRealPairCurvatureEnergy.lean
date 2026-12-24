import integration_tod3.SpinActualSmoothEnergyPairSymmetry
import integration_tod3.SpinActualDiracGreenCurrentAlgebra

/-! For the energy actually integrated in C30R, the real spinor
pairing kills all cross-plane Clifford curvature terms on its own.
The full pointwise vector identity was proved separately; the
energy calculation does not need to reprove pair symmetry in every
written chart just to recover this scalar. -/
namespace EMClassification.Tod3.SpinClifford
open scoped BigOperators
open SpinRegularization EMClassification.SpinEnergy
noncomputable section

theorem actual_spin_real_pair_curvature_trace
    (R : Fin 3→Fin 3→ℝ) (z : Spin) :
    hRe (cl 0 (cl 1 (writtenSpinConnection (R 0) z))+
      cl 0 (cl 2 (writtenSpinConnection (R 1) z))+
      cl 1 (cl 2 (writtenSpinConnection (R 2) z))) z=
      -(R 0 0+R 1 1+R 2 2)/2*sqSpin z := by
  unfold writtenSpinConnection
  spin_components

theorem actual_spin_real_pair_Lichnerowicz
    (z : Spin) (N : SecondSpinJet) (R : Fin 3→Fin 3→ℝ)
    (h₀₁ : N 0 1-N 1 0=writtenSpinConnection (R 0) z)
    (h₀₂ : N 0 2-N 2 0=writtenSpinConnection (R 1) z)
    (h₁₂ : N 1 2-N 2 1=writtenSpinConnection (R 2) z) :
    hRe (diracSquaredAt N) z=
      hRe (roughAt N) z-(R 0 0+R 1 1+R 2 2)/2*sqSpin z := by
  rw [actual_Dsquare_commutator,h₀₁,h₀₂,h₁₂,actual_spin_pair_add_left,
    actual_spin_real_pair_curvature_trace]
  ring

theorem actual_spin_real_Einstein_current
    (z : Spin) (dz : Fin 3→Spin) (N : SecondSpinJet) (R : Fin 3→Fin 3→ℝ)
    (h₀₁ : N 0 1-N 1 0=writtenSpinConnection (R 0) z)
    (h₀₂ : N 0 2-N 2 0=writtenSpinConnection (R 1) z)
    (h₁₂ : N 1 2-N 2 1=writtenSpinConnection (R 2) z) :
    -(R 0 0+R 1 1+R 2 2)*sqSpin z =
      2*(sqSpin (diracJet dz)-gradSquaredAt dz)+lapNormAt z dz N+2*divCurrentAt z dz N := by
  linarith only [actual_lapNorm_split z dz N,actual_divCurrent_split z dz N,
    actual_spin_real_pair_Lichnerowicz z N R h₀₁ h₀₂ h₁₂]

theorem actual_regularizer_energy_from_real_Dirac_current
    (z : Spin) (dz : Fin 3→Spin) (τ : ℝ) (θ dτ : Tangent) (t : 0<τ)
    (R₂ div : ℝ)
    (hdiv : R₂*sqSpin z=2*(sqSpin (diracJet dz)-gradSquaredAt dz)+div)
    (chain : normJet z dz=(4*(f (sqSpin z) τ)^4) • θ-(2*τ) • dτ) :
    let f₀ := f (sqSpin z) τ
    let a := 1/f₀^2
    let W := normJet z dz+(2:ℝ) • diracCurrent z dz
    4*f₀^2*dot θ θ+R₂*f₀^2+
      a*(2*regularizedDefectSq θ z dz+(4/3)*dot (dτ-(3*τ) • θ) (dτ-(3*τ) • θ)) =
      a*(2*sqSpin (diracJet dz)+(4/3)*dot dτ dτ+R₂*τ^2)+a*(div-2*dot θ W) := by
  dsimp only
  let U := sqSpin z
  let F := f U τ
  let v := dot θ θ
  let L := dot θ dτ
  let Q := dot θ (normJet z dz)
  let B := dot θ (diracCurrent z dz)
  have u0 : 0≤U := by
    dsimp [U,sqSpin,hRe]
    nlinarith only [sq_nonneg (z 0).re,sq_nonneg (z 0).im,sq_nonneg (z 1).re,sq_nonneg (z 1).im]
  have hF : F^4=U+τ^2 := source_f_fourth u0
  have fp : 0<F := source_f_positive u0 t
  have q : Q=4*F^4*v-2*τ*L := by
    dsimp [Q,F,U,v,L]
    rw [chain]
    simp [dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have c := smooth_spin_energy_scalar_cancel hF q
  have j := original_Clifford_defect_sq θ z dz
  have r : dot (dτ-(3*τ) • θ) (dτ-(3*τ) • θ)=dot dτ dτ-6*τ*L+9*τ^2*v := by
    dsimp [v,L]
    simp [dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have b : dot θ (normJet z dz+(2:ℝ) • diracCurrent z dz)=Q+2*B := by
    dsimp [Q,B]
    simp [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hRU := congrArg (fun x : ℝ=>R₂*x) hF
  change 4*F^2*v+R₂*F^2+(1/F^2)*(2*regularizedDefectSq θ z dz+
      (4/3)*dot (dτ-(3*τ) • θ) (dτ-(3*τ) • θ)) =
    (1/F^2)*(2*sqSpin (diracJet dz)+(4/3)*dot dτ dτ+R₂*τ^2)+
      (1/F^2)*(div-2*dot θ (normJet z dz+(2:ℝ) • diracCurrent z dz))
  change regularizedDefectSq θ z dz=gradSquaredAt dz+6*U*v-3*Q-2*B at j
  change R₂*U=2*(sqSpin (diracJet dz)-gradSquaredAt dz)+div at hdiv
  rw [r,b,j]
  field_simp [fp.ne']
  nlinarith only [hdiv,hRU,c]

#print axioms actual_spin_real_pair_curvature_trace
#print axioms actual_spin_real_Einstein_current
#print axioms actual_regularizer_energy_from_real_Dirac_current
end
end EMClassification.Tod3.SpinClifford
