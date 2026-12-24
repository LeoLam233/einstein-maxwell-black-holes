import TOD4_MAXIMAL_GRAPH_SYMBOL_R8
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Function
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- A priori slope bound, pressure bracket on the exact zero-to-slope
chord, and coercivity. No uniform lower pressure (angle price) is
used: the derivative has one good spatial term divided by √P
and a nonnegative extra square. -/
theorem actualOuter_physical_signed_pressure_secant_has_uniform_coercivity
    (m a c n d A J b m₀ : ℝ) (m₀0 : 0<m₀) (mL : m₀≤m)
    (a0 : 0<a) (aU : a≤A) (J0 : 0≤J) (b0 : 0<b) (d0 : 0≤d)
    (cU : |c|≤J*d) (nL : b*d^2≤n) (P1 : 0<a-2*c-n) :
    let M := max 1 ((A+2*J)/b)
    let C := A+2*J*M
    d≤M ∧ (∀ t∈Icc (0:ℝ) 1,0<a-2*c*t-n*t^2 ∧ a-2*c*t-n*t^2≤C) ∧
      (m₀/Real.sqrt C)*b*d^2≤graphFluxRay m a c n 1-graphFluxRay m a c n 0 := by
  intro M C
  have A0 : 0<A := a0.trans_le aU
  have n0 : 0≤n := (mul_nonneg b0.le (sq_nonneg _)).trans nL
  have Len : d≤M := by
    by_cases D : d≤1
    · exact D.trans (le_max_left _ _)
    · have d1 : 1<d := lt_of_not_ge D
      have H : b*d^2≤(A+2*J)*d := by
        have K := mul_le_mul_of_nonneg_right (show -(J*d)≤c from (neg_le_neg cU).trans (neg_abs_le c)) (show (0:ℝ)≤2 by norm_num)
        have L := mul_le_mul_of_nonneg_left d1.le A0.le
        nlinarith only [K,L,nL,P1,aU]
      have F : b*d≤A+2*J := by
        apply le_of_mul_le_mul_right _ (zero_lt_one.trans d1)
        nlinarith only [H]
      exact ((le_div_iff₀ b0).mpr (by linarith only [mul_comm d b,F])).trans (le_max_right _ _)
  let p := fun t : ℝ=>a-2*c*t-n*t^2
  have pB (t : ℝ) (T : t∈Icc (0:ℝ) 1) : 0<p t ∧ p t≤C := by
    have lo : 0 < (1-t)*a+t*(a-2*c-n) := by
      rcases T.1.eq_or_lt with t0|t0
      · rw [←t0]
        simpa only [sub_zero,one_mul,zero_mul,add_zero] using a0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr T.2) a0.le) (mul_pos t0 P1)
    have e : 0≤n*t*(1-t) := mul_nonneg (mul_nonneg n0 T.1) (sub_nonneg.mpr T.2)
    have G : -c≤J*d := (neg_le_abs c).trans cU
    have G' := mul_le_mul_of_nonneg_right G T.1
    have L := mul_le_mul_of_nonneg_left Len J0
    have Lt := mul_le_mul_of_nonneg_left T.2 (mul_nonneg J0 d0)
    have N := mul_nonneg n0 (sq_nonneg t)
    exact ⟨by dsimp [p]; nlinarith only [lo,e],by dsimp [p,C]; nlinarith only [G',L,Lt,N,aU]⟩
  let F := graphFluxRay m a c n
  have De (t : ℝ) (T : t∈Icc (0:ℝ) 1) : HasDerivAt F
      (m/Real.sqrt (p t)*(n+(c+t*n)^2/(p t))) t := by
    let q := Real.sqrt (p t)
    let C' := c+t*n
    have Qpos : 0<p t := (pB t T).1
    have q0 : q≠0 := (Real.sqrt_pos.mpr Qpos).ne'
    have td : HasDerivAt (fun x : ℝ=>x) 1 t := hasDerivAt_id t
    have Pd : HasDerivAt p (-(2*C')) t := by
      have J := (((hasDerivAt_const t a).sub (td.const_mul (2*c))).sub ((td.pow 2).const_mul n))
      convert J using 1
      simp only [mul_one,zero_sub,C']
      ring
    have Qd := (Real.hasDerivAt_sqrt Qpos.ne').comp t Pd
    have Nd : HasDerivAt (fun x=>m*(c+x*n)) (m*n) t := by
      simpa only [one_mul] using ((td.mul_const n).const_add c).const_mul m
    have h := Nd.div Qd q0
    change HasDerivAt F (m/q*(n+C'^2/(p t))) t
    refine h.congr_deriv ?_
    change (m*n*q-m*C'*((1/(2*q))* -(2*C')))/q^2=m/q*(n+C'^2/(p t))
    rw [←Real.sq_sqrt Qpos.le]
    change (m*n*q-m*C'*((1/(2*q))* -(2*C')))/q^2=m/q*(n+C'^2/q^2)
    field_simp [q0]
    ring
  have FC : ContinuousOn F (Icc (0:ℝ) 1) := fun t T=>(De t T).continuousAt.continuousWithinAt
  obtain ⟨x,X,H⟩ := exists_deriv_eq_slope F zero_lt_one FC
    (fun t T=>(De t (Ioo_subset_Icc_self T)).differentiableAt.differentiableWithinAt)
  have Q := pB x (Ioo_subset_Icc_self X)
  rw [(De x (Ioo_subset_Icc_self X)).deriv,sub_zero,div_one] at H
  have P : Real.sqrt (p x)≤Real.sqrt C := Real.sqrt_le_sqrt Q.2
  have M' : m₀/Real.sqrt C≤m/Real.sqrt (p x) :=
    (div_le_div_of_nonneg_left m₀0.le (Real.sqrt_pos.mpr Q.1) P).trans
      (div_le_div_of_nonneg_right mL (Real.sqrt_nonneg _))
  have N' : b*d^2≤n+(c+x*n)^2/(p x) :=
    nL.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) Q.1.le))
  refine ⟨Len,pB,?_⟩
  rw [←H]
  have H' := mul_le_mul M' N' (mul_nonneg b0.le (sq_nonneg _))
    (div_nonneg (m₀0.le.trans mL) (Real.sqrt_nonneg _))
  linarith only [H']

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualOuter_physical_signed_pressure_secant_has_uniform_coercivity
