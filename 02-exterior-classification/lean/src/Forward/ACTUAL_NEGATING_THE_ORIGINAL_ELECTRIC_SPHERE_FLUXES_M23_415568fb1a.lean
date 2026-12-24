import TOD2_FORWARD_KN_ACTUAL_FIXED_SIGNED_ORIGINAL_END_CHARGES_COMPLETE_THE_WHOLE_SINGLE_KN_PUBLIC_BRANCH_M22

/-! Reverse the *same* original orientation coherently on every physical
chart. Flipping the sign of its Hodge field flips the electric charge on
every radius and leaves the original Maxwell tensor untouched. -/
namespace EMClassification
open Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M:Type*} [TopologicalSpace M] [ChartedSpace E M]

theorem actual_negating_one_original_orientation_gives_one_physical_Hodge_on_the_entire_same_DOC
    (D:Set M) (g F B:MetricField M) (h:ActualDualOn D g F B) :
    ActualDualOn D g F (-B) := by
  obtain ⟨e,r⟩:=h
  let e':ActualOrientationOn D:=
    { sign:=fun p x=> -(e.sign p x)
      continuous:=fun p=>(e.continuous p).neg
      sign_unit:=by
        intro p x hx hx'
        rcases e.sign_unit p x hx hx' with u|u <;> simp [u]
      transitions:=by
        intro p q y hy hp hq
        simpa only [neg_mul_neg] using e.transitions p q y hy hp hq }
  refine ⟨e',?_⟩
  intro p x hx hx' i j
  change -(coordTensor B p x i j)= -(e.sign p x)*hodgeTwo (coordTensor g p) (coordTensor F p) x i j
  rw [r p x hx hx' i j,neg_mul]

theorem actual_original_sphere_flux_of_negative_two_field_is_its_exact_negative
    (B:MetricField M) (ι:SpaceModel→M) (r:ℝ):
    coordinateSphereFlux (-B) ι r= -(coordinateSphereFlux B ι r) := by
  let d:=fun θ φ:ℝ=>let a:=fun t=>ι (r • angularDirection t φ)
    let b:=fun t=>ι (r • angularDirection θ t)
    B (a θ) (velocity a θ) (velocity b φ)
  change (4*Real.pi)⁻¹*(∫θ in (0:ℝ)..Real.pi,∫φ in (0:ℝ)..2*Real.pi, -(d θ φ))=
    -((4*Real.pi)⁻¹*(∫θ in (0:ℝ)..Real.pi,∫φ in (0:ℝ)..2*Real.pi,d θ φ))
  simp only [intervalIntegral.integral_neg,mul_neg]

end
end EMClassification
#print axioms EMClassification.actual_negating_one_original_orientation_gives_one_physical_Hodge_on_the_entire_same_DOC
#print axioms EMClassification.actual_original_sphere_flux_of_negative_two_field_is_its_exact_negative
