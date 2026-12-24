import integration_tod3.StationaryManuscriptOperands

/-! Conjugation and reality for the actual auxiliary forms, in the
same real coordinate chart. In particular the stationary primitive
is solving a real Θ, not just formal complex component equations. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

def conjugateTwo (P : Two) : Two := fun i j=>star (P i j)

theorem actual_dSlot_star (f : SpaceTimeModel→ℂ) (x : SpaceTimeModel) (i : Ix)
    (hd : DifferentiableAt ℝ f x) :
    dSlot (fun y=>star (f y)) x i=star (dSlot f x i) := by
  let A := Complex.conjLIE.toContinuousLinearMap
  have h : HasFDerivAt (fun y=>star (f y)) (A.comp (fderiv ℝ f x)) x :=
    A.hasFDerivAt.comp x hd.hasFDerivAt
  unfold dSlot
  rw [h.fderiv]
  rfl

theorem actual_dChartTwo_star (P : SpaceTimeModel→Two) (x : SpaceTimeModel)
    (hd : ∀ i j,DifferentiableAt ℝ (fun y=>P y i j) x) (i j k : Ix) :
    dChartTwo (fun y=>conjugateTwo (P y)) x i j k=star (dChartTwo P x i j k) := by
  exact actual_dSlot_star (fun y=>P y j k) x i (hd j k)

theorem actual_conjugate_two_closed (P : SpaceTimeModel→Two) (x : SpaceTimeModel)
    (hd : ∀ i j,DifferentiableAt ℝ (fun y=>P y i j) x) (hc : dTwo (dChartTwo P x)=0) :
    dTwo (dChartTwo (fun y=>conjugateTwo (P y)) x)=0 := by
  funext i j k
  unfold dTwo
  simp only [actual_dChartTwo_star P x hd,← star_add]
  have h := congrArg (fun Q : Three=>Q i j k) hc
  change dChartTwo P x i j k+dChartTwo P x j k i+dChartTwo P x k i j=0 at h
  rw [h,star_zero]
  rfl

theorem actual_iTwo_conjugate_real (T : V4) (P : Two) (i : Ix) :
    iTwo (realToComplexSlot T) (conjugateTwo P) i=star (iTwo (realToComplexSlot T) P i) := by
  unfold iTwo conjugateTwo realToComplexSlot
  rw [star_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [star_mul,mul_comm]
  simp

theorem actual_theta_entries_are_real (χ : SpaceTimeModel→ℂ) (C : SpaceTimeModel→Two)
    (x : SpaceTimeModel) (i j : Ix) :
    (thetaForm χ (fun y=>star (χ y)) C (fun y=>conjugateTwo (C y)) x i j).im=0 := by
  unfold thetaForm conjugateTwo
  have h : star (star (χ x)*C x i j+χ x*star (C x i j)) =
      star (χ x)*C x i j+χ x*star (C x i j) := by
    simp only [star_add,star_mul,star_star]
    ring
  let z : ℂ := star (χ x)*C x i j+χ x*star (C x i j)
  have E : -(z.im)=z.im := by
    have h' : star z=z := h
    simpa only [Complex.star_def,Complex.conj_im] using congrArg Complex.im h'
  change z.im=0
  linarith only [E]

theorem actual_normSq_real_denominator (χ : ℂ) :
    (Complex.normSq χ:ℂ)=star χ*χ := by
  apply Complex.ext <;> simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,mul_comm]

#print axioms actual_dSlot_star
#print axioms actual_conjugate_two_closed
#print axioms actual_iTwo_conjugate_real
#print axioms actual_theta_entries_are_real
#print axioms actual_normSq_real_denominator
end
end EMClassification.Tod3.StationaryTransform

