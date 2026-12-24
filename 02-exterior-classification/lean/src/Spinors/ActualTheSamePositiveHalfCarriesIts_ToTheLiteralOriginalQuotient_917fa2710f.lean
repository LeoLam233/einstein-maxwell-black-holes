import integration_tod3.SpinActualTheSameZeroDefectTurnsItsAlreadyBoundedOriginalScalarCurvatureIntoTheNativeElectricLengthBudget

/-! The genuine positive half is only a relabeling of the original
stationary quotient. The actual match of its G.S and G.fE rows (from
the measured physical double) carries the Dirac zero and the intrinsic
scalar bound back to the very same original Gauss book. In particular
there is no new electric or curvature estimate to be selected at the
recognition stage. -/
namespace EMClassification.Tod3.SpinEnd
open SpinClifford PairedGeometry RestHarmonic
noncomputable section
set_option autoImplicit false

theorem actual_the_same_positive_half_and_original_quotient_Gauss_rows_carry_the_zero_cost_and_the_scalar_bound_back_without_a_second_estimate
    {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    {A : ActualSpatialMetricAtlas M} {C : ActualSpatialMetricAtlas Q}
    (e : M ≃ₜ Q)
    {tPos RPos : M→ℝ} {t R : Q→ℝ}
    {EPos ZPos : RestActualSpatialDivergenceField A}
    {E Z : RestActualSpatialDivergenceField C}
    (GPos : ActualUnreflectedPhysicalPairedGeometry tPos RPos EPos ZPos)
    (G : ActualUnreflectedPhysicalPairedGeometry t R E Z)
    (matchS : ∀ x,GPos.S x=G.S (e x))
    (matchE : ∀ x,GPos.fE x=G.fE (e x))
    (zPos : ∀ x,defectQuadratic (GPos.S x)=0)
    (B : ℝ) (B₀ : 0≤B) (bound : ∀ x,|RPos x|≤B) :
    (∀q,defectQuadratic (G.S q)=0) ∧ (∀x,R (e x)=RPos x) ∧
      (∃ C₀ : ℝ,0≤C₀ ∧ ∀q,|R q|≤C₀) := by
  have z (q : Q) : defectQuadratic (G.S q)=0 := by
    have h := zPos (e.symm q)
    rwa [matchS,e.apply_symm_apply] at h
  have gp := (GPos.actual_the_original_zero_defect_gives_exactly_twice_its_native_electric_square_as_its_own_intrinsic_scalar zPos).2
  have go := (G.actual_the_original_zero_defect_gives_exactly_twice_its_native_electric_square_as_its_own_intrinsic_scalar z).2
  have same (x : M) : R (e x)=RPos x := by
    have g := gp x
    rw [matchE,go (e x)] at g
    linarith only [g]
  refine ⟨z,same,B,B₀,fun q=>?_⟩
  have h := same (e.symm q)
  rw [e.apply_symm_apply] at h
  rw [h]
  exact bound (e.symm q)

#print axioms actual_the_same_positive_half_and_original_quotient_Gauss_rows_carry_the_zero_cost_and_the_scalar_bound_back_without_a_second_estimate
end
end EMClassification.Tod3.SpinEnd
