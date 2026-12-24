import C30RTod5ActualSignedBothEndCapsR2
import C30RTod5TheUnroundedExtremePowerCurrentHasItsOriginalStrictInteriorSignAndExactBudget
import C30RTod5TheActualSignedEndBarrierKeepsItsExactPhysicalPowerGraphOutsideTheRoundedJoinR3

namespace EMClassification.Tod4
open Set Filter
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_genuine_rounded_radius_keeps_its_true_lower_quarter_scale
    (e d:ℝ)(E:0<e):e/4≤c30rTod5PhysicalSignedEndRadius e d:=by
  let z:ℝ:=(e/4+|d|)/e
  have small:(5/16:ℝ)≤z ∨ z≤5/16:=le_total _ _
  have V:(1/4:ℝ)≤c30rRealRoundedRadius z:=by
    rcases small with Z|Z
    · let ψ:=c30rRealRoundingRatio z
      have pos:0≤ψ:=Real.smoothTransition.nonneg _
      have up:ψ≤1:=Real.smoothTransition.le_one _
      have lower:=mul_nonneg pos (show 0≤z-1/4 by linarith only [Z])
      have r:=mul_nonneg (sub_nonneg.mpr up) (show (0:ℝ)≤1/3-1/4 by norm_num)
      change 1/4≤(1-ψ)/3+ψ*z
      nlinarith only [lower,r]
    · rw [c30r_the_two_fixed_smooth_physical_scales_give_one_literal_transition_with_a_positive_rounded_radius.2.2.2.2.2.2.1 z Z]
      norm_num
  change e/4≤e*c30rRealRoundedRadius z
  exact (show e/4=e*(1/4) by ring) ▸ mul_le_mul_of_nonneg_left V E.le

set_option maxHeartbeats 0 in
/-- The production of the inner cap barrier uses the actual originally
installed rounded radius, not a hypothetical even positive radius.
It has the same original power graph everywhere outside the purely
rounded portion, and the true signed first derivative through the
join has a strict current and uniformly small height error. -/
theorem c30rTod5_the_actual_rounded_extreme_signed_radius_installs_the_original_strict_power_current_and_its_own_scaled_height_bound
    (e R k p B r₀:ℝ)(E:0<e)(ER:e<R)(P:0<k)(S:0<p)(P1:p<1)
    (small:k*p*(2*R)^(1-p)≤1/2)
    (ref:ℝ)(refO:ref∈Ioo (3*e/16) R):
    let x:=c30rTod5PhysicalSignedEndRadius e
    let β:=fun d:ℝ=>B+k*((e/4+d)^(-p)-r₀^(-p))
    ∃ (q h:ℝ→ℝ),
      ContDiffOn ℝ ∞ h (Ioo (-R) R) ∧
      (∀ z∈Ioo (-R) R,h (-z)=h z) ∧
      EqOn h β (Ioo (3*e/16) R) ∧
      (∀ z∈Icc (0:ℝ) (e/4),|h z-β (e/4)|≤32*k*p*e^(-p)) ∧
      ∀ z∈Ioo (-R) R,
        0<1-(x z)^4*(deriv h z)^2 ∧
        (x z)^3*deriv h z/Real.sqrt (1-(x z)^4*(deriv h z)^2)=q z ∧ deriv q z<0:=by
  intro x β
  let a:=e/4
  let ψ:=fun d:ℝ=>Real.smoothTransition ((d+e/8)/(e/16))
  let ρ:=fun d:ℝ=>a+d*ψ d
  have ψp(z:ℝ):0≤ψ z:=Real.smoothTransition.nonneg _
  have ψu(z:ℝ):ψ z≤1:=Real.smoothTransition.le_one _
  have ψ0(z:ℝ)(Z:z≤ -e/8):ψ z=0:=Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith only [Z]) (by positivity))
  have ψ1(z:ℝ)(Z:-e/16≤z):ψ z=1:=Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (show 0<e/16 by positivity)).mpr (by linarith only [Z]))
  have ρP(z:ℝ):0<ρ z:=by
    by_cases h:z≤ -e/8
    · dsimp only [ρ]; rw [ψ0 _ h,mul_zero,add_zero]; positivity
    · by_cases g:0≤z
      · exact add_pos_of_pos_of_nonneg (by dsimp only [a]; positivity:0<a) (mul_nonneg g (ψp z))
      · have t:z≤z*ψ z:=by
          have j:=mul_nonneg (neg_nonneg.mpr (le_of_not_ge g)) (sub_nonneg.mpr (ψu z))
          nlinarith only [j]
        change 0<a+z*ψ z
        dsimp only [a]
        linarith only [t,lt_of_not_ge h,E]
  have ρU(z:ℝ)(Z:z<R):ρ z≤2*R:=by
    have H:0<R:=E.trans ER
    change e/4+z*ψ z≤2*R
    by_cases j:0≤z
    · have m:z*ψ z≤z:=mul_le_of_le_one_right j (ψu z)
      linarith only [m,ER,Z,H]
    · have m:z*ψ z≤0:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge j) (ψp z)
      linarith only [m,H,ER]
  have ρC:ContDiff ℝ ∞ ρ:=
    contDiff_const.add (contDiff_id.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).div_const (e/16))))
  have ρid(z:ℝ)(Z:-e/16≤z):ρ z=a+z:=by
    dsimp only [ρ];rw [ψ1 z Z,mul_one]
  let b:=fun d:ℝ=> -(k*p)*ρ d^(-p-1)
  let Q:=fun d:ℝ=>(ρ d)^3*b d/Real.sqrt (1-(ρ d)^4*(b d)^2)
  let U:=Ioo (-R) R
  have expC(c:ℝ):ContDiffOn ℝ ∞ (fun d=>ρ d^c) U:=by
    have C:ContDiffOn ℝ ∞ (fun z=>Real.exp (c*Real.log (ρ z))) U:=
      (contDiffOn_const.mul (ρC.contDiffOn.log (fun z _=>(ρP z).ne'))).exp
    apply C.congr
    intro z _
    rw [mul_comm,←Real.rpow_def_of_pos (ρP z)]
  have bC:ContDiffOn ℝ ∞ b U:=contDiffOn_const.mul (expC (-p-1))
  have qP(z:ℝ)(Z:z<R):0<1-(ρ z)^4*(b z)^2:=by
    have A:k*p*(ρ z)^(1-p)≤1/2:=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ρP z).le (ρU z Z) (by linarith only [P1])) (by positivity)).trans small
    have j:=c30rTod5_the_true_unrounded_extreme_power_current_has_its_own_strict_sign_and_scaled_radial_budget
      k p (ρ z) 0 P S P1 (by simpa only [add_zero] using ρP z) (by simpa only [add_zero] using A)
    simpa only [add_zero,b] using j.1
  have Qc:ContDiffOn ℝ ∞ Q U:=by
    have C₃:ContDiffOn ℝ ∞ (fun z=>(ρ z)^3) U:=ρC.contDiffOn.pow 3
    have C₄:ContDiffOn ℝ ∞ (fun z=>(ρ z)^4) U:=ρC.contDiffOn.pow 4
    have D:ContDiffOn ℝ ∞ (fun z=>1-(ρ z)^4*(b z)^2) U:=contDiffOn_const.sub (C₄.mul (bC.pow 2))
    exact (C₃.mul bC).div (D.sqrt (fun z Z=>(qP z Z.2).ne'))
      (fun z Z=>(Real.sqrt_pos.2 (qP z Z.2)).ne')
  have exactQ(z:ℝ)(Z:-e/16≤z):
      Q z=(a+z)^3*(-(k*p)*(a+z)^(-p-1))/
        Real.sqrt (1-(a+z)^4*(-(k*p)*(a+z)^(-p-1))^2):=by
    change (ρ z)^3*(-(k*p)*ρ z^(-p-1))/Real.sqrt (1-(ρ z)^4*(-(k*p)*ρ z^(-p-1))^2)=_
    rw [ρid z Z]
  have pq(z:ℝ)(Z:z∈Ico (0:ℝ) R):
      0<1-(a+z)^4*(-(k*p)*(a+z)^(-p-1))^2 ∧ Q z<0 ∧ deriv Q z<0 ∧
      |Q z|≤2*k*p*(a+z)^(2-p):=by
    have pos:0<a+z:=add_pos_of_pos_of_nonneg (by positivity) Z.1
    have m:a+z≤2*R:=by dsimp only [a]; linarith only [ER,Z.2,E]
    have h:k*p*(a+z)^(1-p)≤1/2:=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pos.le m (by linarith only [P1])) (by positivity)).trans small
    have prop:=c30rTod5_the_true_unrounded_extreme_power_current_has_its_own_strict_sign_and_scaled_radial_budget
      k p a z P S P1 pos h
    let g:=fun z:ℝ=>(a+z)^3*(-(k*p)*(a+z)^(-p-1))/
        Real.sqrt (1-(a+z)^4*(-(k*p)*(a+z)^(-p-1))^2)
    have ev:Q=ᶠ[𝓝 z] g:=by
      filter_upwards [Ioi_mem_nhds ((show -e/16<0 by linarith).trans_le Z.1)] with y Y
      exact exactQ y Y.le
    exact ⟨prop.1,(ev.eq_of_nhds.trans_lt prop.2.1),ev.deriv_eq.trans_lt prop.2.2.1,
      by rw [ev.eq_of_nhds];exact prop.2.2.2⟩
  obtain ⟨_,_,literal,_,xs,xp,xe⟩:=c30rTod5_the_actual_signed_radial_band_has_a_single_smooth_positive_plateau_with_its_old_native_units e E
  have Xlit(z:ℝ)(Z:3*e/16<z):x z=a+z:=by
    have zp:0<z:=(show 0<3*e/16 by positivity).trans Z
    change c30rTod5PhysicalRoundedEndRadius e (a+|z|)=_
    rw [abs_of_pos zp,literal]
    dsimp only [a]
    linarith only [Z]
  have xC:ContDiff ℝ ∞ x := xs
  have Bder(z:ℝ)(Z:0<a+z):HasDerivAt β (-(k*p)*(a+z)^(-p-1)) z:=by
    have Az:HasDerivAt (fun t:ℝ=>a+t) 1 z:=(hasDerivAt_id' z).const_add a
    have Rz:HasDerivAt (fun t:ℝ=>t^(-p)) (-p*(a+z)^(-p-1)) (a+z):=
      Real.hasDerivAt_rpow_const (Or.inl Z.ne')
    have b:=(((((Rz.comp z Az).sub_const (r₀^(-p))).const_mul k).const_add B))
    convert b using 1 <;> simp [β,Function.comp_def] <;> ring
  let low:ℝ:=a^3
  let hi:ℝ:=2*k*p*e^(2-p)
  have budget(z:ℝ)(Z:z∈Icc (0:ℝ) (e/4)):low≤(x z)^3 ∧ |Q z|≤hi:=by
    have hz:a≤c30rTod5PhysicalSignedEndRadius e z:=c30rTod5_genuine_rounded_radius_keeps_its_true_lower_quarter_scale e z E
    have Pz:0<a+z:=add_pos_of_pos_of_nonneg (by positivity) Z.1
    have dt:z<R:=Z.2.trans_lt (by linarith)
    refine ⟨?_,(pq z ⟨Z.1,dt⟩).2.2.2.trans ?_⟩
    · exact pow_le_pow_left₀ (by positivity) hz 3
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow Pz.le (by dsimp only [a];linarith only [Z.2,E]) (by linarith only [P1])
  obtain ⟨q,h,hs,he,flux,outer,height⟩:=
    c30rTod5_the_actual_end_power_barrier_extends_across_its_signed_join_without_changing_its_real_outer_height
      R (e/8) (3*e/16) ref (e/4) (by positivity) (by linarith) (by linarith)
      refO ⟨by linarith,by linarith⟩
      (fun z=>(x z)^3) (fun z=>(x z)^4) Q β
      (xC.pow 3).contDiffOn (xC.pow 4).contDiffOn Qc
      (fun z _=>pow_pos (xp z) 3) (fun z _=>pow_nonneg (xp z).le 4)
      (fun z _=>by simp only [x,xe]) (fun z _=>by simp only [x,xe])
      (fun z Z=>(pq z Z).2.1) (fun z Z=>(pq z Z).2.2.1)
      (fun z Z=>by
        have zp:0<z:=(show 0<3*e/16 by positivity).trans Z.1
        have D:=Bder z (add_pos (by positivity) zp)
        refine ⟨D.differentiableAt,?_,?_⟩
        · rw [D.deriv,Xlit z Z.1]
          exact (pq z ⟨zp.le,Z.2⟩).1
        · rw [D.deriv,Xlit z Z.1,exactQ z (by linarith)])
      low hi (by dsimp only [low];positivity) budget
  refine ⟨q,h,hs,he,outer,?_,flux⟩
  intro z Z
  have quotient:hi/low*(e/4)=32*k*p*e^(-p):=by
    dsimp only [hi,low,a]
    have w:e^(2:ℝ)=e^2:=Real.rpow_natCast e 2
    rw [Real.rpow_sub E,w,Real.rpow_neg E.le]
    field_simp [E.ne',(Real.rpow_pos_of_pos E p).ne'] <;> ring
  calc
    _≤hi/low*(e/4-z):=height z Z
    _≤hi/low*(e/4):=mul_le_mul_of_nonneg_left (sub_le_self _ Z.1) (by dsimp only [hi,low,a];positivity)
    _=_:=quotient

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_rounded_extreme_signed_radius_installs_the_original_strict_power_current_and_its_own_scaled_height_bound
