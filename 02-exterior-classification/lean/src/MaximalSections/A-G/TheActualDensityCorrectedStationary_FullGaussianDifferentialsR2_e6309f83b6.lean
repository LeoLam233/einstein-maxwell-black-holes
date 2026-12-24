import TOD4_DEGENERATE_END_ACTUAL_NH_NORMALIZED_PULLBACK_R3

namespace EMClassification.Tod4
open Set Function ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
local notation "Z" => actualNHSpacetimePhase E

/-- The two scalar functions are the exact same density time and
physical log depth, expressed in the original material phase. -/
def c30rTod5RawPhysicalDensityTime (Γ:E→ℝ)(σ:ℝ)(p:Z):ℝ :=
  σ*(p.1+Γ p.2.2/p.2.1)
def c30rTod5RawPhysicalDensityDepth (Γ:E→ℝ)(p:Z):ℝ :=
  Real.log (Γ p.2.2)-Real.log p.2.1

theorem c30rTod5_the_same_true_density_clock_and_depth_pay_their_full_original_time_radial_and_angular_differentials
    (Γ:E→ℝ)(σ:ℝ)(p:Z)(rp:0<p.2.1)(gp:0<Γ p.2.2)
    (dg:DifferentiableAt ℝ Γ p.2.2) :
    DifferentiableAt ℝ (c30rTod5RawPhysicalDensityTime Γ σ) p ∧
    DifferentiableAt ℝ (c30rTod5RawPhysicalDensityDepth Γ) p ∧
    ∀u:Z,
      fderiv ℝ (c30rTod5RawPhysicalDensityTime Γ σ) p u =
        σ*(u.1+fderiv ℝ Γ p.2.2 u.2.2/p.2.1-Γ p.2.2*u.2.1/p.2.1^2) ∧
      fderiv ℝ (c30rTod5RawPhysicalDensityDepth Γ) p u =
        fderiv ℝ Γ p.2.2 u.2.2/Γ p.2.2-u.2.1/p.2.1 := by
  let V:Z→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ (ℝ×E)
  let B:Z→L[ℝ](ℝ×E):=ContinuousLinearMap.snd ℝ ℝ (ℝ×E)
  let R:Z→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ E).comp B
  let Y:Z→L[ℝ]E:=(ContinuousLinearMap.snd ℝ ℝ E).comp B
  let J:Z→L[ℝ]ℝ:=(fderiv ℝ Γ p.2.2).comp Y
  have g:HasFDerivAt (Γ ∘ Y) J p:=dg.hasFDerivAt.comp p Y.hasFDerivAt
  have inv := (hasDerivAt_inv rp.ne').comp_hasFDerivAt p R.hasFDerivAt
  have lr := (Real.hasDerivAt_log rp.ne').comp_hasFDerivAt p R.hasFDerivAt
  have lg := (Real.hasDerivAt_log gp.ne').comp_hasFDerivAt p g
  have dT:= (V.hasFDerivAt.add (g.mul inv)).const_mul σ
  have dL:=lg.sub lr
  have t:(fun x:Z=>σ*(V x+(Γ ∘ Y) x*((fun s:ℝ=>s⁻¹)∘R) x))=c30rTod5RawPhysicalDensityTime Γ σ:=by
    funext x
    simp only [c30rTod5RawPhysicalDensityTime,Function.comp_apply,div_eq_mul_inv]
    rfl
  have l:(Real.log ∘ (Γ ∘ Y))-(Real.log∘R)=c30rTod5RawPhysicalDensityDepth Γ:=rfl
  change HasFDerivAt (fun x:Z=>σ*(V x+(Γ ∘ Y) x*((fun s:ℝ=>s⁻¹)∘R) x)) _ p at dT
  rw [t] at dT
  rw [l] at dL
  refine ⟨dT.differentiableAt,dL.differentiableAt,?_⟩
  intro u
  constructor
  · rw [dT.fderiv]
    change σ*(u.1+(Γ p.2.2*(-(p.2.1^2)⁻¹*u.2.1)+p.2.1⁻¹*fderiv ℝ Γ p.2.2 u.2.2))=_
    simp only [div_eq_mul_inv]
    ring
  · rw [dL.fderiv]
    change (Γ p.2.2)⁻¹*fderiv ℝ Γ p.2.2 u.2.2-p.2.1⁻¹*u.2.1=_
    simp only [div_eq_mul_inv]
    ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_density_clock_and_depth_pay_their_full_original_time_radial_and_angular_differentials
