import C30RTod5TheSamePhysicalDoubleHasOneOriginalRadialComparisonHeightThroughBothPagesAndItsGenuineRoundedJoin

namespace EMClassification.Tod4
open Set Filter
open scoped ContDiff
noncomputable section
set_option autoImplicit false

/-- The same actual signed profile, chosen once before comparing the
graph, has a filling-independent bound everywhere up to its true
outer reference sphere. No smoothness of the original radius across
the join is being assumed. -/
theorem c30rTod5_the_same_nondegenerate_rounded_profile_has_its_true_uniform_upper_bound
    (e r₀ κ k p B:ℝ)(E:0<e)(F:e<r₀)(K:0<κ)(A:0<k)(P:0<p)
    (small:κ*k*p*(4*r₀)^p≤1/2):
    let R:=2*r₀
    let x:=fun s=>κ*c30rTod5PhysicalSignedEndRadius e s
    let β:=fun s:ℝ=>B+k*(r₀^p-(e/4+s)^p)
    ∃q h:ℝ→ℝ,
      ContDiffOn ℝ ∞ h (Ioo (-R) R) ∧
      (∀s∈Ioo (-R) R,h (-s)=h s) ∧
      EqOn h β (Ioo (3*e/16) R) ∧ h (r₀-e/4)=B ∧
      (∀r∈Icc (e/4) r₀,h (r-e/4)≤B+k*(1+8*p)*r₀^p) ∧
      ∀s∈Ioo (-R) R,
        0<1-(x s)^2*(deriv h s)^2 ∧
        (x s)^2*deriv h s/Real.sqrt (1-(x s)^2*(deriv h s)^2)=q s ∧ deriv q s<0:=by
  intro R x β
  have rpos:0<r₀:=E.trans F
  have er:e<R:=by dsimp only [R];linarith
  have lo:r₀-e/4∈Ioo (3*e/16) R:=by dsimp only [R];exact ⟨by linarith,by linarith⟩
  obtain ⟨q,h,hC,even,eq,osc,rad⟩:=
    c30rTod5_the_actual_rounded_nondegenerate_signed_radius_installs_the_original_strict_power_current_and_both_bounded_heights
      e R κ k p B r₀ E er K A P (by convert small using 2 <;> dsimp only [R] <;> ring) (r₀-e/4) lo
  have endval:h (r₀-e/4)=B:=by
    rw [eq lo]
    simp only [β,add_sub_cancel]
    ring_nf
  refine ⟨q,h,hC,even,eq,endval,?_,rad⟩
  intro r Rr
  have ro:0<r:=(show 0<e/4 by positivity).trans_le Rr.1
  let w:=r-e/4
  have raw(t:ℝ)(T:0<e/4+t):β t≤B+k*r₀^p:=by
    change B+k*(r₀^p-(e/4+t)^p)≤B+k*r₀^p
    have P:=mul_nonneg A.le (Real.rpow_nonneg T.le p)
    linarith only [P]
  have U:0≤8*k*p*r₀^p:=by positivity
  by_cases near:r-e/4≤e/4
  · have Q:w∈Icc (0:ℝ) (e/4):=⟨sub_nonneg.mpr Rr.1,near⟩
    have d:= (le_abs_self (h w-β (e/4))).trans (osc w Q)
    have pow := Real.rpow_le_rpow E.le F.le P.le
    have pr:=mul_le_mul_of_nonneg_left pow (show 0≤8*k*p by positivity)
    have z:=raw (e/4) (by positivity)
    nlinarith only [d,pr,z]
  · have O:w∈Ioo (3*e/16) R:=by
      dsimp only [w,R]
      exact ⟨by linarith only [lt_of_not_ge near,E],by linarith only [Rr.2,E,rpos]⟩
    change h w≤_
    rw [eq O]
    linarith only [raw w (by dsimp only [w];convert ro using 1 <;> ring),U]

theorem c30rTod5_the_same_extreme_rounded_profile_has_its_true_original_power_bound_with_no_loss_at_the_join
    (e r₀ k p B:ℝ)(E:0<e)(F:e<r₀)(A:0<k)(P:0<p)(P1:p<1)
    (small:k*p*(4*r₀)^(1-p)≤1/2):
    let R:=2*r₀
    let x:=c30rTod5PhysicalSignedEndRadius e
    let β:=fun s:ℝ=>B+k*((e/4+s)^(-p)-r₀^(-p))
    ∃q h:ℝ→ℝ,
      ContDiffOn ℝ ∞ h (Ioo (-R) R) ∧
      (∀s∈Ioo (-R) R,h (-s)=h s) ∧
      EqOn h β (Ioo (3*e/16) R) ∧ h (r₀-e/4)=B ∧
      (∀r∈Icc (e/4) r₀,h (r-e/4)≤B+k*(1+32*p)*r^(-p)) ∧
      ∀s∈Ioo (-R) R,
        0<1-(x s)^4*(deriv h s)^2 ∧
        (x s)^3*deriv h s/Real.sqrt (1-(x s)^4*(deriv h s)^2)=q s ∧ deriv q s<0:=by
  intro R x β
  have rpos:0<r₀:=E.trans F
  have er:e<R:=by dsimp only [R];linarith
  have lo:r₀-e/4∈Ioo (3*e/16) R:=by dsimp only [R];exact ⟨by linarith,by linarith⟩
  obtain ⟨q,h,hC,even,eq,osc,rad⟩:=
    c30rTod5_the_actual_rounded_extreme_signed_radius_installs_the_original_strict_power_current_and_its_own_scaled_height_bound
      e R k p B r₀ E er A P P1 (by convert small using 2 <;> dsimp only [R] <;> ring) (r₀-e/4) lo
  have endval:h (r₀-e/4)=B:=by
    rw [eq lo]
    simp only [β,add_sub_cancel]
    ring_nf
  refine ⟨q,h,hC,even,eq,endval,?_,rad⟩
  intro r Rr
  have ro:0<r:=(show 0<e/4 by positivity).trans_le Rr.1
  let w:=r-e/4
  have raw(t:ℝ):β t≤B+k*(e/4+t)^(-p):=by
    change B+k*((e/4+t)^(-p)-r₀^(-p))≤B+k*(e/4+t)^(-p)
    have P:=mul_nonneg A.le (Real.rpow_nonneg rpos.le (-p))
    linarith only [P]
  have U:0≤32*k*p*r^(-p):=by positivity
  by_cases near:r-e/4≤e/4
  · have Q:w∈Icc (0:ℝ) (e/4):=⟨sub_nonneg.mpr Rr.1,near⟩
    have d:=(le_abs_self (h w-β (e/4))).trans (osc w Q)
    have pow := Real.rpow_le_rpow_of_nonpos ro (show r≤e by linarith only [near,E]) (neg_nonpos.mpr P.le)
    have pr:=mul_le_mul_of_nonneg_left pow (show 0≤32*k*p by positivity)
    have nearr:r≤e/4+e/4:=by linarith only [near]
    have q:(e/4+e/4)^(-p)≤r^(-p):=Real.rpow_le_rpow_of_nonpos ro nearr (neg_nonpos.mpr P.le)
    have v:β (e/4)≤B+k*r^(-p):=by
      have a:=raw (e/4)
      have b:=mul_le_mul_of_nonneg_left q A.le
      linarith only [a,b]
    nlinarith only [d,pr,v]
  · have O:w∈Ioo (3*e/16) R:=by
      dsimp only [w,R]
      exact ⟨by linarith only [lt_of_not_ge near,E],by linarith only [Rr.2,E,rpos]⟩
    change h w≤_
    rw [eq O]
    have d:=raw w
    rw [show e/4+w=r by dsimp only [w];ring] at d
    linarith only [d,U]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_nondegenerate_rounded_profile_has_its_true_uniform_upper_bound
#print axioms EMClassification.Tod4.c30rTod5_the_same_extreme_rounded_profile_has_its_true_original_power_bound_with_no_loss_at_the_join
