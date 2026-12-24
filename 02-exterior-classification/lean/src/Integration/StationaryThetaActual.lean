import integration_tod3.StationaryMaxwellActualChart

/-! C30R L3007–3015. The actual two-form receiving the local
stationary primitive is closed, and contraction with the same T is
the actual gradient of D=χ\barχ. No division by χ is used here. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators
noncomputable section

def thetaForm (χ χbar : SpaceTimeModel→ℂ) (C Cbar : SpaceTimeModel→Two)
    (x : SpaceTimeModel) : Two :=
  fun i j=>χbar x*C x i j+χ x*Cbar x i j

theorem actual_theta_jet (χ χbar : SpaceTimeModel→ℂ) (C Cbar : SpaceTimeModel→Two)
    (x : SpaceTimeModel)
    (hdχ : DifferentiableAt ℝ χ x) (hdχbar : DifferentiableAt ℝ χbar x)
    (hdC : ∀ i j,DifferentiableAt ℝ (fun y=>C y i j) x)
    (hdCbar : ∀ i j,DifferentiableAt ℝ (fun y=>Cbar y i j) x)
    (i j k : Ix) :
    dChartTwo (thetaForm χ χbar C Cbar) x i j k =
      dSlot χbar x i*C x j k+χbar x*dSlot (fun y=>C y j k) x i+
      (dSlot χ x i*Cbar x j k+χ x*dSlot (fun y=>Cbar y j k) x i) := by
  change dSlot (fun y=>χbar y*C y j k+χ y*Cbar y j k) x i = _
  rw [dSlot_add i (f:=fun y=>χbar y*C y j k) (g:=fun y=>χ y*Cbar y j k)
    (hdχbar.mul (hdC j k)) (hdχ.mul (hdCbar j k)),dSlot_mul i hdχbar (hdC j k),
    dSlot_mul i hdχ (hdCbar j k)]

theorem actual_theta_closed
    (χ χbar : SpaceTimeModel→ℂ) (C Cbar : SpaceTimeModel→Two) (T : One)
    (x : SpaceTimeModel)
    (hdχ : DifferentiableAt ℝ χ x) (hdχbar : DifferentiableAt ℝ χbar x)
    (hdC : ∀ i j,DifferentiableAt ℝ (fun y=>C y i j) x)
    (hdCbar : ∀ i j,DifferentiableAt ℝ (fun y=>Cbar y i j) x)
    (Cs : skew (C x)) (bs : skew (Cbar x))
    (Cc : dTwo (dChartTwo C x)=0) (bc : dTwo (dChartTwo Cbar x)=0)
    (CT : iTwo T (C x)=chartPotentialOne χ x)
    (bT : iTwo T (Cbar x)=chartPotentialOne χbar x)
    (orthog : wedge22 (Cbar x) (C x)=0) :
    dTwo (dChartTwo (thetaForm χ χbar C Cbar) x)=0 := by
  funext i j k
  have t := interior_of_wedge22 T (Cbar x) (C x) bs Cs i j k
  rw [orthog,CT,bT] at t
  have z : iFour T 0 i j k=0 := by simp [iFour]
  rw [z] at t
  have h0 := congrArg (fun M : Three=>M i j k) Cc
  have h1 := congrArg (fun M : Three=>M i j k) bc
  change dSlot (fun y=>C y j k) x i+dSlot (fun y=>C y k i) x j+
    dSlot (fun y=>C y i j) x k=0 at h0
  change dSlot (fun y=>Cbar y j k) x i+dSlot (fun y=>Cbar y k i) x j+
    dSlot (fun y=>Cbar y i j) x k=0 at h1
  unfold dTwo
  rw [actual_theta_jet χ χbar C Cbar x hdχ hdχbar hdC hdCbar,
    actual_theta_jet χ χbar C Cbar x hdχ hdχbar hdC hdCbar,
    actual_theta_jet χ χbar C Cbar x hdχ hdχbar hdC hdCbar]
  unfold wedge12 chartPotentialOne at t
  change _=0
  linear_combination -t+χbar x*h0+χ x*h1

theorem actual_theta_contraction
    (χ χbar : SpaceTimeModel→ℂ) (C Cbar : SpaceTimeModel→Two) (T : One)
    (x : SpaceTimeModel)
    (hdχ : DifferentiableAt ℝ χ x) (hdχbar : DifferentiableAt ℝ χbar x)
    (CT : iTwo T (C x)=chartPotentialOne χ x)
    (bT : iTwo T (Cbar x)=chartPotentialOne χbar x) :
    iTwo T (thetaForm χ χbar C Cbar x)=chartPotentialOne (fun y=>χ y*χbar y) x := by
  funext i
  have h : iTwo T (thetaForm χ χbar C Cbar x) i =
      χbar x*iTwo T (C x) i+χ x*iTwo T (Cbar x) i := by
    unfold thetaForm iTwo
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    ring
  rw [h,CT,bT]
  unfold chartPotentialOne
  rw [dSlot_mul i hdχ hdχbar]
  ring

#print axioms actual_theta_jet
#print axioms actual_theta_closed
#print axioms actual_theta_contraction
end
end EMClassification.Tod3.StationaryTransform

