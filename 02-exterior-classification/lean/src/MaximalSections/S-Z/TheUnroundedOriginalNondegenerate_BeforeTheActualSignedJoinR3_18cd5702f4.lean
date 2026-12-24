import C30RTod5TheActualRindlerPowerGraphPaysBothQuantitativeMeanCurvatureMarginsOnItsOwnWholeFixedRatioAnnulusR4

namespace EMClassification.Tod4
open Set Filter
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- The single unrounded power current is prescribed independently
of the smoothing of the actual cap radius. It has strict sign and
strict radial derivative at every sufficiently small positive
radius, not merely on one comparison annulus. -/
theorem c30rTod5_the_true_unrounded_positive_gravity_power_current_has_its_own_strict_sign_and_scaled_radial_budget
    (κ k p a s:ℝ)(K:0<κ)(A:0<k)(P:0<p)(R:0<a+s)
    (small:κ*k*p*(a+s)^p≤1/2):
    let ρ:=a+s
    let b:=fun t:ℝ=> -(k*p)*(a+t)^(p-1)
    let q:=fun t:ℝ=>(κ*(a+t))^2*b t/
      Real.sqrt (1-(κ*(a+t))^2*(b t)^2)
    0<1-(κ*ρ)^2*(b s)^2 ∧ q s<0 ∧ deriv q s<0 ∧
    |q s|≤2*κ^2*k*p*ρ^(p+1):=by
  intro ρ b q
  have high:(0:ℝ)≤κ*k*p*ρ^p:=by positivity
  have sq:(κ*k*p*ρ^p)^2≤(1/2:ℝ)^2:=by
    nlinarith only [mul_nonneg (sub_nonneg.mpr small)
      (show 0≤1/2+κ*k*p*ρ^p by linarith only [high])]
  have zpos:(t:ℝ)→0<a+t→
      (κ*(a+t))^2*(b t)^2=(κ*k*p)^2*(a+t)^(2*p) ∧
      (κ*(a+t))^2*b t= -(κ^2*k*p)*(a+t)^(p+1):=by
    intro t T
    let r:=a+t
    have w:r^2*(r^(p-1))^2=r^(2*p):=by
      rw [←Real.rpow_natCast r 2,←Real.rpow_natCast (r^(p-1)) 2,←Real.rpow_mul T.le,←Real.rpow_add T]
      congr 1
      push_cast
      ring
    have v:r^2*r^(p-1)=r^(p+1):=by
      rw [←Real.rpow_natCast r 2,←Real.rpow_add T]
      congr 1
      push_cast
      ring
    change (κ*r)^2*(-(k*p)*r^(p-1))^2=(κ*k*p)^2*r^(2*p) ∧
      (κ*r)^2*(-(k*p)*r^(p-1))= -(κ^2*k*p)*r^(p+1)
    constructor
    · rw [←w];ring
    · rw [←v];ring
  have pow:ρ^(2*p)=(ρ^p)^2:=by
    rw [←Real.rpow_natCast (ρ^p) 2,←Real.rpow_mul R.le]
    norm_num [mul_comm,ρ]
  have pressure:(3/4:ℝ)≤1-(κ*ρ)^2*(b s)^2:=by
    rw [(zpos s R).1,pow]
    change 3/4≤1-(κ*k*p)^2*(ρ^p)^2
    nlinarith only [sq]
  have pres:0<1-(κ*k*p)^2*ρ^(2*p):=by
    rw [←(zpos s R).1]
    exact (by norm_num:(0:ℝ)<3/4).trans_le pressure
  let f:=graphBarrierModelFlux (κ^2*k*p) ((κ*k*p)^2) (p+1) (2*p)
  have y:f ρ=q s:=by
    change -(κ^2*k*p)*ρ^(p+1)/Real.sqrt (1-(κ*k*p)^2*ρ^(2*p))=q s
    rw [←(zpos s R).1,←(zpos s R).2]
  have ev:q=ᶠ[𝓝 s] (f∘fun t:ℝ=>a+t):=by
    have Z:∀ᶠt:ℝ in 𝓝 s,0<a+t:=by
      exact (continuous_const.add continuous_id).continuousAt.eventually (Ioi_mem_nhds R)
    filter_upwards [Z] with t T
    change (κ*(a+t))^2*b t/Real.sqrt (1-(κ*(a+t))^2*(b t)^2)=_
    rw [(zpos t T).1,(zpos t T).2]
    rfl
  have f₁:deriv f ρ≤ -(κ^2*k*p)*(p+1)*ρ^p:=by
    have h:=graphBarrierModelFlux_negative_bound (κ^2*k*p) ((κ*k*p)^2) (p+1) (2*p) ρ
      (by positivity) (sq_nonneg _) (by positivity) (by positivity) R pres
    rwa [add_sub_cancel_right] at h
  have F:deriv f ρ<0:=f₁.trans_lt (by
    rw [neg_mul,neg_mul]
    exact neg_neg_of_pos (by positivity:0<κ^2*k*p*(p+1)*ρ^p))
  have D:deriv q s=deriv f ρ:=by
    rw [ev.deriv_eq]
    have H:HasDerivAt (fun t:ℝ=>a+t) 1 s:=(hasDerivAt_id' s).const_add a
    exact ((differentiableAt_of_deriv_ne_zero F.ne).hasDerivAt.comp s H).deriv.trans (mul_one _)
  have sqrtHalf:(1/2:ℝ)≤Real.sqrt (1-(κ*ρ)^2*(b s)^2):=by
    calc
      _=Real.sqrt (1/4:ℝ):=by rw [show (1/4:ℝ)=(1/2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
      _≤_:=Real.sqrt_le_sqrt ((by norm_num:(1/4:ℝ)≤3/4).trans pressure)
  have dpos:0<Real.sqrt (1-(κ*ρ)^2*(b s)^2):=(by norm_num:(0:ℝ)<1/2).trans_le sqrtHalf
  have qq:q s= -(κ^2*k*p)*ρ^(p+1)/Real.sqrt (1-(κ*ρ)^2*(b s)^2):=by
    change (κ*ρ)^2*b s/Real.sqrt (1-(κ*ρ)^2*(b s)^2)=_
    rw [(zpos s R).2]
  refine ⟨(by norm_num:(0:ℝ)<3/4).trans_le pressure,?_,D.symm ▸ F,?_⟩
  · rw [qq]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity:0<κ^2*k*p)) (Real.rpow_pos_of_pos R _)) dpos
  · rw [qq,abs_div,abs_of_pos dpos,abs_mul,abs_of_pos (Real.rpow_pos_of_pos R _),abs_neg,abs_of_pos (by positivity:0<κ^2*k*p)]
    apply (div_le_iff₀ dpos).2
    have E:=mul_le_mul_of_nonneg_left sqrtHalf (show 0≤2*κ^2*k*p*ρ^(p+1) by positivity)
    nlinarith only [E]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_unrounded_positive_gravity_power_current_has_its_own_strict_sign_and_scaled_radial_budget
