import integration_tod3.SpinNormalizationJet
import integration_tod3.SpinDiracRayFactor
import Mathlib.Tactic.FinCases

/-! C30R L5005–5013, L5074–5090. Genuine Clifford consequences
of a nonzero parallel normalized spinor, together with the actual
scalar transport of its norm along a path. -/
namespace EMClassification.Tod3.SpinClifford

open Set Filter MeasureTheory

noncomputable section

theorem spin_norm_parallel_coefficient (a v : Tangent) (z : Spin) :
    hRe (clV a (clV v z)) z = -dot a v*sqSpin z := by spin_components

theorem actual_parallel_norm_rate (a v : Tangent) (z dz : Spin)
    (h : dz=(-1/2:ℂ) • clV a (clV v z)) :
    2*hRe dz z=dot a v*sqSpin z := by
  rw [h]
  spin_components

theorem actual_conformal_parallel_jet (du V : Tangent) (z dz : Spin)
    (h : dz=(-1/2:ℂ) • clV du (clV V z)) :
    dz-(1/2:ℂ) • ((dot du V:ℂ) • z)-
      (1/2:ℂ) • (clV V (clV du z)+(dot du V:ℂ) • z)=0 := by
  rw [h]
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [Pi.sub_apply,Complex.sub_re,Complex.sub_im] <;> spin_components

theorem actual_clifford_basis_isometry (i : Fin 3) (z : Spin) :
    sqSpin (cl i z)=sqSpin z := by
  fin_cases i <;> spin_components

theorem actual_real_scale_spin_sq (c : ℝ) (z : Spin) :
    sqSpin ((c:ℂ) • z)=c^2*sqSpin z := by spin_components

theorem actual_normal_plane_curvature_zero {κ : ℝ} {z : Spin}
    (i j : Fin 3) (z0 : 0<sqSpin z)
    (parallel_curv : ((-κ/2 : ℝ):ℂ) • cl i (cl j z)=0) : κ=0 := by
  have w := congrArg sqSpin parallel_curv
  rw [actual_real_scale_spin_sq,actual_clifford_basis_isometry,
    actual_clifford_basis_isometry] at w
  have zZ : sqSpin (0:Spin)=0 := by simp [sqSpin,hRe]
  rw [zZ] at w
  have h := (mul_eq_zero.mp w).resolve_right z0.ne'
  nlinarith only [h]

/-- A normalized parallel spinor's positive norm at one point cannot
vanish elsewhere along its ordinary path of transport. -/
theorem actual_parallel_norm_path {u a : ℝ→ℝ} (ac : Continuous a)
    (du : ∀ t,HasDerivAt u (a t*u t) t) (s t : ℝ) :
    u t=u s*Real.exp (∫ l in s..t,a l) := by
  let M : ℝ→ℝ := fun y => EMClassification.Tod3.SpinEnd.spinRayIntegratingFactor s (fun l=>2*a l) y
  have pm (l : ℝ) : 0<M l := EMClassification.Tod3.SpinEnd.positive_spin_ray_factor _ _ _
  have d (l : ℝ) : HasDerivAt M (a l*M l) l := by
    have Ac : Continuous (fun y => 2*a y) := continuous_const.mul ac
    have H := EMClassification.Tod3.SpinEnd.spin_ray_factor_derivative s Ac l
    change HasDerivAt M (2*a l/2*M l) l at H
    have e : 2*a l/2=a l := by ring
    rwa [e] at H
  let C := fun l => u l/M l
  have z (l : ℝ) : HasDerivAt C 0 l := by
    have D := (du l).div (d l) (pm l).ne'
    convert D using 1
    ring
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=C) (f':=fun _=>0) (a:=s) (b:=t) (fun x _=>z x) (intervalIntegrable_const (c:=(0:ℝ)))
  have er : u t/M t=u s/M s := by apply sub_eq_zero.mp; simpa [C] using ft.symm
  have start : M s=1 := by simp [M,EMClassification.Tod3.SpinEnd.spinRayIntegratingFactor]
  rw [start,div_one] at er
  rw [(div_eq_iff (pm t).ne').mp er]
  unfold M EMClassification.Tod3.SpinEnd.spinRayIntegratingFactor
  rw [intervalIntegral.integral_const_mul]
  congr 2
  ring

#print axioms actual_parallel_norm_rate
#print axioms actual_conformal_parallel_jet
#print axioms actual_normal_plane_curvature_zero
#print axioms actual_parallel_norm_path

end
end EMClassification.Tod3.SpinClifford
