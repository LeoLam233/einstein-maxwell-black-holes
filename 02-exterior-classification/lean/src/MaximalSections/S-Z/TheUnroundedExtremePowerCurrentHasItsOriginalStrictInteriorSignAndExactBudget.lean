import C30RTod5TheActualRindlerPowerGraphPaysBothQuantitativeMeanCurvatureMarginsOnItsOwnWholeFixedRatioAnnulusR4

namespace EMClassification.Tod4
open Set Filter
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- The original unrounded extremal power current is prescribed independently
of the smoothing of the actual cap radius. It has strict sign and
strict radial derivative at every sufficiently small positive
radius, not merely on one comparison annulus. -/
theorem c30rTod5_the_true_unrounded_extreme_power_current_has_its_own_strict_sign_and_scaled_radial_budget
    (k p a s:ℝ)(A:0<k)(P:0<p)(P1:p<1)(R:0<a+s)
    (small:k*p*(a+s)^(1-p)≤1/2):
    let ρ:=a+s
    let b:=fun t:ℝ=> -(k*p)*(a+t)^(-p-1)
    let q:=fun t:ℝ=>(a+t)^3*b t/
      Real.sqrt (1-(a+t)^4*(b t)^2)
    0<1-ρ^4*(b s)^2 ∧ q s<0 ∧ deriv q s<0 ∧
    |q s|≤2*k*p*ρ^(2-p):=by
  intro ρ b q
  have high:(0:ℝ)≤k*p*ρ^(1-p):=by positivity
  have sq:(k*p*ρ^(1-p))^2≤(1/2:ℝ)^2:=by
    nlinarith only [mul_nonneg (sub_nonneg.mpr small)
      (show 0≤1/2+k*p*ρ^(1-p) by linarith only [high])]
  have zpos:(t:ℝ)→0<a+t→
      (a+t)^4*(b t)^2=(k*p)^2*(a+t)^(2*(1-p)) ∧
      (a+t)^3*b t= -(k*p)*(a+t)^(2-p):=by
    intro t T
    let r:=a+t
    have w:r^4*(r^(-p-1))^2=r^(2*(1-p)):=by
      rw [←Real.rpow_natCast r 4,←Real.rpow_natCast (r^(-p-1)) 2,←Real.rpow_mul T.le,←Real.rpow_add T]
      congr 1
      push_cast
      ring
    have v:r^3*r^(-p-1)=r^(2-p):=by
      rw [←Real.rpow_natCast r 3,←Real.rpow_add T]
      congr 1
      push_cast
      ring
    change r^4*(-(k*p)*r^(-p-1))^2=(k*p)^2*r^(2*(1-p)) ∧
      r^3*(-(k*p)*r^(-p-1))= -(k*p)*r^(2-p)
    constructor
    · rw [←w];ring
    · rw [←v];ring
  have pow:ρ^(2*(1-p))=(ρ^(1-p))^2:=by
    rw [←Real.rpow_natCast (ρ^(1-p)) 2,←Real.rpow_mul R.le]
    norm_num [mul_comm,ρ]
  have pressure:(3/4:ℝ)≤1-ρ^4*(b s)^2:=by
    rw [(zpos s R).1,pow]
    change 3/4≤1-(k*p)^2*(ρ^(1-p))^2
    nlinarith only [sq]
  have pres:0<1-(k*p)^2*ρ^(2*(1-p)):=by
    rw [←(zpos s R).1]
    exact (by norm_num:(0:ℝ)<3/4).trans_le pressure
  let f:=graphBarrierModelFlux (k*p) ((k*p)^2) (2-p) (2*(1-p))
  have y:f ρ=q s:=by
    change -(k*p)*ρ^(2-p)/Real.sqrt (1-(k*p)^2*ρ^(2*(1-p)))=q s
    rw [←(zpos s R).1,←(zpos s R).2]
  have ev:q=ᶠ[𝓝 s] (f∘fun t:ℝ=>a+t):=by
    have Z:∀ᶠt:ℝ in 𝓝 s,0<a+t:=by
      exact (continuous_const.add continuous_id).continuousAt.eventually (Ioi_mem_nhds R)
    filter_upwards [Z] with t T
    change (a+t)^3*b t/Real.sqrt (1-(a+t)^4*(b t)^2)=_
    rw [(zpos t T).1,(zpos t T).2]
    rfl
  have f₁:deriv f ρ≤ -(k*p)*(2-p)*ρ^(1-p):=by
    have h:=graphBarrierModelFlux_negative_bound (k*p) ((k*p)^2) (2-p) (2*(1-p)) ρ
      (by positivity) (sq_nonneg _) (by linarith only [P1]) (by linarith only [P1]) R pres
    rwa [show 2-p-1=1-p by ring] at h
  have F:deriv f ρ<0:=f₁.trans_lt (by
    rw [neg_mul,neg_mul]
    exact neg_neg_of_pos (mul_pos (mul_pos (mul_pos A P) (by linarith only [P1])) (Real.rpow_pos_of_pos R _)))
  have D:deriv q s=deriv f ρ:=by
    rw [ev.deriv_eq]
    have H:HasDerivAt (fun t:ℝ=>a+t) 1 s:=(hasDerivAt_id' s).const_add a
    exact ((differentiableAt_of_deriv_ne_zero F.ne).hasDerivAt.comp s H).deriv.trans (mul_one _)
  have sqrtHalf:(1/2:ℝ)≤Real.sqrt (1-ρ^4*(b s)^2):=by
    calc
      _=Real.sqrt (1/4:ℝ):=by rw [show (1/4:ℝ)=(1/2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
      _≤_:=Real.sqrt_le_sqrt ((by norm_num:(1/4:ℝ)≤3/4).trans pressure)
  have dpos:0<Real.sqrt (1-ρ^4*(b s)^2):=(by norm_num:(0:ℝ)<1/2).trans_le sqrtHalf
  have qq:q s= -(k*p)*ρ^(2-p)/Real.sqrt (1-ρ^4*(b s)^2):=by
    change ρ^3*b s/Real.sqrt (1-ρ^4*(b s)^2)=_
    rw [(zpos s R).2]
  refine ⟨(by norm_num:(0:ℝ)<3/4).trans_le pressure,?_,D.symm ▸ F,?_⟩
  · rw [qq]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos A P)) (Real.rpow_pos_of_pos R _)) dpos
  · rw [qq,abs_div,abs_of_pos dpos,abs_mul,abs_of_pos (Real.rpow_pos_of_pos R _),abs_neg,abs_of_pos (mul_pos A P)]
    apply (div_le_iff₀ dpos).2
    have E:=mul_le_mul_of_nonneg_left sqrtHalf (show 0≤2*k*p*ρ^(2-p) by positivity)
    nlinarith only [E]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_unrounded_extreme_power_current_has_its_own_strict_sign_and_scaled_radial_budget
