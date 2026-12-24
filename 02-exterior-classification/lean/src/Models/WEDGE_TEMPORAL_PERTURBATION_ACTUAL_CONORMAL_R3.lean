import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! C30R §4: the exact weak/spatial derivative at a regular
graph point under the temporal sinh deformation, followed
by the genuine pointwise comparison cost. A lower margin on
the old future cone beats the physical cone change. -/
namespace EMClassification.WedgeTurn
open Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem original_sinh_scalar_actual_hasDerivAt (t:ℝ) :
    HasDerivAt Real.sinh (Real.cosh t) t := by
  have d₁ : HasDerivAt (fun y:ℝ=>Real.exp (-y)) (-Real.exp (-t)) t := by
    have d := (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)
    simpa only [Function.comp_def,id,one_mul,mul_neg,mul_one] using d
  have d := ((Real.hasDerivAt_exp t).sub d₁).div_const 2
  have E : Real.sinh=(fun y:ℝ=>(Real.exp y-Real.exp (-y))/2) := funext Real.sinh_eq
  rw [E,Real.cosh_eq]
  simpa only [Pi.sub_apply,sub_neg_eq_add] using d

theorem original_wedge_actual_time_height_conormal
    (s:E→ℝ) (τ:ℝ×E→ℝ) (x:E) (ε a:ℝ)
    (sd:DifferentiableAt ℝ s x) (td:DifferentiableAt ℝ τ (s x,x))
    (p:ℝ×E) :
    let z := fun x:E=>(s x,x)
    let old : E→L[ℝ]ℝ := fderiv ℝ s x
    let v := fderiv ℝ τ (z x)
    let h := fun y=>s y-ε*Real.sinh (a*τ (z y))
    let ℓ := p.1-old p.2
    let k := ε*a*Real.cosh (a*τ (z x))
    p.1-fderiv ℝ h x p.2=(1-k*v (1,0))*ℓ+k*v p := by
  intro z old v h ℓ k
  let I := ContinuousLinearMap.id ℝ E
  have zd : HasFDerivAt z (old.prod I) x := sd.hasFDerivAt.prodMk I.hasFDerivAt
  have tv : HasFDerivAt τ v (z x) := td.hasFDerivAt
  have τd : HasFDerivAt (τ∘z) (v.comp (old.prod I)) x := tv.comp x zd
  have ad := τd.const_mul a
  have sh := (original_sinh_scalar_actual_hasDerivAt (a*τ (z x))).hasFDerivAt.comp x ad
  have hd := sd.hasFDerivAt.sub (sh.const_mul ε)
  have val := congrArg (fun L:E→L[ℝ]ℝ=>L p.2) hd.fderiv
  change fderiv ℝ h x p.2=_ at val
  rw [val]
  simp only [_root_.sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply,_root_.smul_apply,smul_eq_mul]
  have e : (old p.2,p.2)=(old p.2-p.1) • ((1,0):ℝ×E)+p := by
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_one]
      ring
    · simp
  change p.1-(old p.2-ε*(a*v (old p.2,p.2)*Real.cosh (a*τ (z x))))=_
  rw [e,map_add,map_smul]
  unfold ℓ k
  ring

theorem original_wedge_sinh_new_cone_margin
    (ell t v new err c a ε:ℝ)
    (e0:0<ε) (a0:0<a) (c0:0<c) (ell0:0≤ell) (tc:c≤v)
    (oldCoefficient:0≤1-ε*a*Real.cosh t*err)
    (coneError:new≥(1-ε*a*Real.cosh t*err)*ell+ε*a*Real.cosh t*v-c*ε*|Real.sinh t|)
    (large:1<a) :
    ε*Real.cosh t*c*(a-1)≤new ∧ 0<new := by
  have csh : 0<Real.cosh t := Real.cosh_pos t
  have sh : |Real.sinh t|≤Real.cosh t := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) csh.le
    rw [sq_abs]
    have h := Real.cosh_sq_sub_sinh_sq t
    linarith only [h]
  have D := mul_nonneg oldCoefficient ell0
  have V := mul_le_mul_of_nonneg_left tc (by positivity : 0≤ε*a*Real.cosh t)
  have P := mul_le_mul_of_nonneg_left sh (by positivity : 0≤c*ε)
  have lo : ε*Real.cosh t*c*(a-1)≤new := by nlinarith only [D,V,P,coneError]
  refine ⟨lo,?_⟩
  exact (mul_pos (mul_pos (mul_pos e0 csh) c0) (sub_pos.mpr large)).trans_le lo

end
end EMClassification.WedgeTurn
#print axioms EMClassification.WedgeTurn.original_wedge_actual_time_height_conormal
#print axioms EMClassification.WedgeTurn.original_wedge_sinh_new_cone_margin
