import integration_tod3.RecoveryActualRoundConeCenter
import integration_tod3.RecoveryActualRoundSphereStableFrame
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The actual same flat conic development splits its original
h into the unit parallel direction and the actual sphere pullback.
Every occurrence of dn is the Fréchet derivative of the original
normalized direction; the vanishing cross terms follow from the
sphere constraint on a whole germ. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualRecoveryConeDirection (Y : SpaceModel→SpaceModel) (ℓ : SpaceModel→ℝ)
    (c : SpaceModel) (x : SpaceModel) : SpaceModel :=
  Real.exp (-ℓ x) • (Y x-c)

theorem actual_recovery_cone_polar_pointwise_metric
    (Y : SpaceModel→SpaceModel) (ℓ : SpaceModel→ℝ) (c x : SpaceModel)
    (Yd : DifferentiableAt ℝ Y x) (ℓd : DifferentiableAt ℝ ℓ x)
    (radius : ∀ᶠ y in 𝓝 x,‖Y y-c‖=Real.exp (ℓ y))
    (h : SpaceModel→SpaceModel→ℝ)
    (γ : ∀ v w,inner ℝ (fderiv ℝ Y x v) (fderiv ℝ Y x w)=
      (Real.exp (ℓ x))^2*h v w) :
    let n := actualRecoveryConeDirection Y ℓ c
    ‖n x‖=1 ∧ (∀ v,inner ℝ (n x) (fderiv ℝ n x v)=0) ∧
    ∀ v w,h v w=fderiv ℝ ℓ x v*fderiv ℝ ℓ x w+
      inner ℝ (fderiv ℝ n x v) (fderiv ℝ n x w) := by
  let n := actualRecoveryConeDirection Y ℓ c
  let r := Real.exp (ℓ x)
  let L := fderiv ℝ ℓ x
  let M := fderiv ℝ n x
  let A := fderiv ℝ Y x
  have e : ∀ᶠ y in 𝓝 x,‖n y‖=1 := radius.mono (fun y hy=>by
    change ‖Real.exp (-ℓ y) • (Y y-c)‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),hy,
      ←Real.exp_add,neg_add_cancel,Real.exp_zero])
  have n1 : ‖n x‖=1 := e.self_of_nhds
  have nd : DifferentiableAt ℝ n x := by
    exact ℓd.neg.exp.smul (Yd.sub_const c)
  have e2 : (fun y=>‖n y‖^2)=ᶠ[𝓝 x](fun _=>(1:ℝ)) :=
    e.mono (fun y hy=>by change ‖n y‖^2=1; rw [hy,one_pow])
  have t : fderiv ℝ (fun y=>‖n y‖^2) x=0 :=
    e2.fderiv_eq.trans ((hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).fderiv)
  have Q := nd.hasFDerivAt.norm_sq.fderiv
  change fderiv ℝ (fun y=>‖n y‖^2) x=2 • (innerSL ℝ (n x)).comp M at Q
  rw [t] at Q
  have tangent (v : SpaceModel) : inner ℝ (n x) (M v)=0 := by
    have E := congrArg (fun J : SpaceModel→L[ℝ]ℝ=>J v) Q
    simp only [zero_apply,smul_apply,ContinuousLinearMap.comp_apply] at E
    change 0=(2:ℕ) • inner ℝ (n x) (M v) at E
    rw [two_nsmul] at E
    linarith only [E]
  have F : (fun y=>Real.exp (ℓ y) • n y)=(fun y=>Y y-c) := by
    funext y
    change Real.exp (ℓ y) • (Real.exp (-ℓ y) • (Y y-c))=Y y-c
    rw [smul_smul,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
  have D := (ℓd.hasFDerivAt.exp.smul nd.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>Real.exp (ℓ y) • n y) x=
    r • M+ContinuousLinearMap.smulRight (r • L) (n x) at D
  rw [F,(Yd.hasFDerivAt.sub_const c).fderiv] at D
  have a (v : SpaceModel) : A v=r • (L v • n x+M v) := by
    have E := congrArg (fun J : SpaceModel→L[ℝ]SpaceModel=>J v) D
    simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul] at E
    change A v=r • M v+(r*L v) • n x at E
    rw [E,smul_add,smul_smul,add_comm]
  have nN : inner ℝ (n x) (n x)=1 := by rw [real_inner_self_eq_norm_sq,n1,one_pow]
  refine ⟨n1,tangent,fun v w=>?_⟩
  have E : inner ℝ (A v) (A w)=r^2*(L v*L w+inner ℝ (M v) (M w)) := by
    have tan' : inner ℝ (M v) (n x)=0 := by rw [real_inner_comm,tangent]
    rw [a v,a w,real_inner_smul_left,real_inner_smul_right]
    simp only [inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,
      nN,tan',tangent,mul_zero,zero_add,add_zero,mul_one]
    ring
  have R := γ v w
  change inner ℝ (A v) (A w)=r^2*h v w at R
  exact mul_left_cancel₀ (pow_ne_zero _ (Real.exp_pos (ℓ x)).ne') (R.symm.trans E)

#print axioms actual_recovery_cone_polar_pointwise_metric
end
end EMClassification.Tod3.Recovery

