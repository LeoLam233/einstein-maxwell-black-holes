import TOD2_NORM_ORDINARY_TWO_JET_BUDGET_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! A positive temporal square controls the inverse square root of
the same real clock. We differentiate an actual germ, so no
derivatives of the lower bound or a separate observer are assumed. -/
namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology BigOperators ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "D" => @normActualOrdinaryPartial E _ _

theorem actualGraph_positive_power_first (q : E→ℝ) (x u : E) (p : ℝ)
    (hq : DifferentiableAt ℝ q x) (hp : 0<q x) :
    D (fun y=>q y^p) u x=(p*q x^(p-1))*D q u x := by
  have H := (Real.hasDerivAt_rpow_const (p:=p) (x:=q x) (Or.inl hp.ne')).comp_hasFDerivAt x hq.hasFDerivAt
  have K := congrArg (fun L : E→L[ℝ]ℝ=>L u) H.fderiv
  simpa only [normActualOrdinaryPartial,Function.comp_def,smul_apply,smul_eq_mul] using K

theorem actualGraph_positive_power_second (q : E→ℝ) (x u v : E) (p : ℝ)
    (hq : ContDiffAt ℝ 2 q x) (hp : 0<q x) :
    D (D (fun y=>q y^p) u) v x =
      (p*(p-1)*q x^(p-2))*D q v x*D q u x+(p*q x^(p-1))*D (D q u) v x := by
  have ev : D (fun y=>q y^p) u=ᶠ[𝓝 x] (fun y=>(p*q y^(p-1))*D q u y) := by
    filter_upwards [hq.eventually (by decide),hq.continuousAt.eventually (Ioi_mem_nhds hp)] with y hy hy'
    exact actualGraph_positive_power_first q y u p (hy.differentiableAt (by decide)) hy'
  have he : D (D (fun y=>q y^p) u) v x=D (fun y=>(p*q y^(p-1))*D q u y) v x :=
    congrArg (fun L : E→L[ℝ]ℝ=>L v) ev.fderiv_eq
  have d := hq.differentiableAt (by decide)
  have hR := (Real.hasDerivAt_rpow_const (p:=p-1) (x:=q x) (Or.inl hp.ne')).comp_hasFDerivAt x d.hasFDerivAt
  have h₁ := norm_actual_ordinary_partial_mul (fun y=>p*q y^(p-1)) (D q u) x v
    (hR.const_mul p).differentiableAt (norm_actual_ordinary_partial_C1 q x u hq)
  have h₂ := norm_actual_ordinary_partial_mul (fun _ : E=>p) (fun y=>q y^(p-1)) x v
    (differentiableAt_const _) hR.differentiableAt
  have hZ : D (fun _ : E=>p) v x=0 := by
    unfold normActualOrdinaryPartial
    simp
  rw [he,h₁,h₂,hZ,actualGraph_positive_power_first q x v (p-1) d hp]
  rw [show p-1-1=p-2 by ring]
  ring

theorem actualGraph_nonpositive_power_two_jet
    (q : E→ℝ) (x u v : E) (p L C : ℝ) (hP : p≤0) (hL : 0<L)
    (hLower : L≤q x) (hC : 0≤C)
    (hQ : NormActualTwoJetBudget q x u v C 1 1) :
    let F := |p| * L^(p-1)*C
    let S := |p*(p-1)| * L^(p-2)*C^2
    NormActualTwoJetBudget (fun y=>q y^p) x u v (L^p+F+S) 1 1 := by
  let F := |p| * L^(p-1)*C
  let S := |p*(p-1)| * L^(p-2)*C^2
  have q0 : 0<q x := hL.trans_le hLower
  have f0 : 0≤F := by positivity
  have s0 : 0≤S := by positivity
  have l0 : 0≤L^p := Real.rpow_nonneg hL.le _
  have p₁ := Real.rpow_le_rpow_of_nonpos hL hLower (show p-1≤0 by linarith only [hP])
  have p₂ := Real.rpow_le_rpow_of_nonpos hL hLower (show p-2≤0 by linarith only [hP])
  have first (w : E) (hw : |D q w x|≤C) : |D (fun y=>q y^p) w x|≤F := by
    rw [actualGraph_positive_power_first q x w p (hQ.reg.differentiableAt (by decide)) q0,abs_mul,abs_mul,
      abs_of_nonneg (Real.rpow_nonneg q0.le _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left p₁ (abs_nonneg _)) hw (abs_nonneg _) (by positivity)
  have second : |D (D (fun y=>q y^p) u) v x|≤S+F := by
    rw [actualGraph_positive_power_second q x u v p hQ.reg q0]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · simp only [abs_mul,abs_of_nonneg (Real.rpow_nonneg q0.le _)]
      have h₁ : |p| * |p-1| * q x^(p-2) ≤ |p| * |p-1| * L^(p-2) :=
        mul_le_mul_of_nonneg_left p₂ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have h₂ := mul_le_mul h₁ (show |D q v x|≤C by simpa only [mul_one] using hQ.dv)
        (abs_nonneg _) (by positivity)
      have h₃ := mul_le_mul h₂ (show |D q u x|≤C by simpa only [mul_one] using hQ.du)
        (abs_nonneg _) (by positivity)
      unfold S
      rw [abs_mul,pow_two]
      exact h₃.trans_eq (by ring)
    · simp only [abs_mul,abs_of_nonneg (Real.rpow_nonneg q0.le _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left p₁ (abs_nonneg _))
        (by simpa only [mul_one] using hQ.second) (abs_nonneg _) (by positivity)
  have hVal : |q x^p|≤L^p := by
    rw [abs_of_nonneg (Real.rpow_nonneg q0.le _)]
    exact Real.rpow_le_rpow_of_nonpos hL hLower hP
  refine ⟨?_,hVal.trans (by linarith only [f0,s0]),?_,?_,?_⟩
  · exact (Real.contDiffAt_rpow_const_of_ne (p:=p) q0.ne').comp x hQ.reg
  · simpa only [mul_one] using (first u (by simpa only [mul_one] using hQ.du)).trans
      (show F≤L^p+F+S by linarith only [l0,s0])
  · simpa only [mul_one] using (first v (by simpa only [mul_one] using hQ.dv)).trans
      (show F≤L^p+F+S by linarith only [l0,s0])
  · simpa only [mul_one] using second.trans (show S+F≤L^p+F+S by linarith only [l0])

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_positive_power_first
#print axioms EMClassification.Tod4.actualGraph_positive_power_second
#print axioms EMClassification.Tod4.actualGraph_nonpositive_power_two_jet
