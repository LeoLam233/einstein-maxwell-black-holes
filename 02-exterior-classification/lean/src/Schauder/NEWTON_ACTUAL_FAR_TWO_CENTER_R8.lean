import TOD4_SCHAUDER_NEWTON_ACTUAL_SHIFTED_ANNULUS_TRANSLATE_R7

/-! Uniform difference of the two genuine truncated far integrals.
The common region and both disagreement shells refer to the same
source in the original Euclidean volume. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualNewton_far_annuli_two_center_holder
    (u : SpaceModel→ℝ) (hu : Continuous u) (x d : SpaceModel) (R α B C : ℝ)
    (hd : d≠0) (hR : 2*‖d‖<R) (hα : 0≤α) (hα₁ : α<1)
    (hB : 0≤B) (hU : ∀ y,|u y|≤B) (hC : 0≤C)
    (hH : ∀ y z,|u y-u z|≤C*‖y-z‖^α) (i j : Ix3) :
    let s := ‖d‖
    let A := graphNewtonCenteredOpenClosedAnnulus 0 (2*s) R
    let K := fun y=>graphNewtonHessian y i j
    let V := (384*graphNewtonScale*C)*(4*Real.pi)*((2:ℝ)^(α-1)*s^α/(1-α))
    let U := 4*graphNewtonScale*C*(4*s)^α*(4*Real.pi*Real.log 3)+
      4*graphNewtonScale*(2*B)*((4*Real.pi)*(2*s/(R-s)))
    |(∫ y in A,K y*(u (x-y)-u x))-(∫ y in A,K y*(u (x+d-y)-u (x+d)))|≤V+2*U := by
  intro s A K V U
  let T := graphNewtonCenteredOpenClosedAnnulus (-d) (2*s) R
  let P := graphNewtonCenteredOpenClosedAnnulus d (2*s) R
  let f := fun y=>u (x-y)-u x
  let F := fun y=>K y*f y
  let G := fun y=>K (y+d)*f y
  have hs : 0<s := norm_pos_iff.mpr hd
  have ha : 0<2*s := by positivity
  have hX (y : SpaceModel) : |f y|≤C*‖y‖^α := by
    have h := hH (x-y) x
    rw [show x-y-x= -y by abel,norm_neg] at h
    exact h
  have hU₀ (y : SpaceModel) : |f y|≤2*B := by
    have h := (abs_sub (u (x-y)) (u x)).trans (add_le_add (hU _) (hU _))
    linarith only [h]
  have c_f : Continuous f := (hu.comp (continuous_const.sub continuous_id)).sub continuous_const
  have hNear (y : SpaceModel) : |f y|≤C*(‖y‖+s)^α :=
    (hX y).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (by linarith only [hs]) hα) hC)
  have hNear₂ (y : SpaceModel) : |f (y-d)|≤C*(‖y‖+s)^α :=
    (hX _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      (norm_sub_le y d) hα) hC)
  have mA : MeasurableSet A := graphNewtonCenteredOpenClosedAnnulus_measurable _ _ _
  have mT : MeasurableSet T := graphNewtonCenteredOpenClosedAnnulus_measurable _ _ _
  have mP : MeasurableSet P := graphNewtonCenteredOpenClosedAnnulus_measurable _ _ _
  have FI : IntegrableOn F A := actualNewton_Hessian_integrable_outer_annulus u hu.measurable x B
    (2*s) R ha hB hU i j
  have Q := actualNewton_shifted_far_annulus_change_constant u hu.measurable x d (2*s) R B
    ha hR.le hB hU i j
  change |(∫ y in A,F y)-(∫ y in A,K y*(u (x+d-y)-u (x+d)))|≤_
  rw [Q.2]
  have D := actualNewton_integral_two_domains_bound F G A T mA mT FI Q.1
  have C₀ := (actualNewton_far_common_region_bound u hu.measurable x d α C hα₁ hC hd
    hX i j (A∩T) (mA.inter mT) (fun y hy=>by
      have L : 2*s<‖y-(0:SpaceModel)‖ := hy.1.1
      simpa only [sub_zero] using L)).2
  have e₀ (y : SpaceModel) : |F y-G y|=|(K (y+d)-K y)*f y| := by
    rw [show F y-G y= -((K (y+d)-K y)*f y) by dsimp only [F,G]; ring,abs_neg]
  simp_rw [e₀] at D
  have C₁ := (actualNewton_shifted_annulus_absolute_price f c_f (-d) R α C (2*B)
    (neg_ne_zero.mpr hd) (by simpa only [norm_neg] using hR) hα hC (by positivity)
    (fun y=>by simpa only [norm_neg] using hNear y) hU₀ i j).2
  have C₂ := (actualNewton_shifted_annulus_absolute_price (fun y=>f (y-d))
    (c_f.comp (continuous_id.sub continuous_const)) d R α C (2*B) hd hR hα hC (by positivity)
    hNear₂ (fun y=>hU₀ _) i j).2
  have D₂ := actualNewton_translate_restricted_Integral d (A\P) (mA.diff mP)
    (fun y=>|K y*f (y-d)|)
  rw [preimage_sdiff,(actualNewton_shift_two_actual_annuli d (2*s) R).1,
    (actualNewton_shift_two_actual_annuli d (2*s) R).2] at D₂
  change (∫ y in T\A,|K (y+d)*f (y+d-d)|)=_ at D₂
  simp only [add_sub_cancel_right] at D₂
  change (∫ y in T\A,|G y|)=_ at D₂
  rw [D₂] at D
  have C₁' : (∫ y in A\T,|F y|)≤U := by simpa only [norm_neg] using C₁
  have C₂' : (∫ y in A\P,|K y*f (y-d)|)≤U := C₂
  exact D.trans (by linarith only [C₀,C₁',C₂'])

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualNewton_far_annuli_two_center_holder
