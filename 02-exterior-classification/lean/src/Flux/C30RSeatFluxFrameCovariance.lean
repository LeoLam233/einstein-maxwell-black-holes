import _native_ldh_flux_15.C30RSeatFluxPhysicalOuterRows
import integration_tod3.RecoveryActualSpinCoframeOverlap

/-! The scalar switch and the full Maxwell field pair are the same physical
objects through an arbitrary *moving* proper orthogonal change of triad. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic SpinEnd EMClassification.PairedFlux
open scoped Topology BigOperators Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false


theorem dot_on_transposed_legs (Q:SpinRealMatrix) (x y:V3):
    dot3 (Q *ᵥ x) y=dot3 x (Q.transpose *ᵥ y):=by
  simp [dot3,Matrix.mulVec,dotProduct,Fin.sum_univ_three];ring

theorem actual_oriented_triple_density_transforms_by_its_own_measured_determinant
    (Q:SpinRealMatrix) (z x y:V3):
    dot3 (Q *ᵥ z) (cross3 (Q *ᵥ x) (Q *ᵥ y))=Q.det*dot3 z (cross3 x y):=by
  simp [dot3,cross3,Matrix.det_fin_three,Matrix.mulVec,dotProduct,Fin.sum_univ_three];ring

theorem actual_proper_frame_change_transports_the_exact_paired_cross
    (Q:SpinRealMatrix)(orth:Q.transpose*Q=1)(oriented:Q.det=1)(x y:V3):
    Q *ᵥ (cross3 x y)=cross3 (Q *ᵥ x) (Q *ᵥ y):=by
  have paired (z:V3):
      dot3 z (Q.transpose *ᵥ cross3 (Q *ᵥ x) (Q *ᵥ y))=dot3 z (cross3 x y):=by
    rw [←dot_on_transposed_legs,actual_oriented_triple_density_transforms_by_its_own_measured_determinant,oriented,one_mul]
  have back:Q.transpose *ᵥ cross3 (Q *ᵥ x) (Q *ᵥ y)=cross3 x y:=by
    funext i;fin_cases i
    · simpa [dot3] using paired ![1,0,0]
    · simpa [dot3] using paired ![0,1,0]
    · simpa [dot3] using paired ![0,0,1]
  have id:Q⁻¹=Q.transpose:=Matrix.inv_eq_left_inv orth
  have both:Q*Q.transpose=1:=by
    rw [←id,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (oriented ▸ one_ne_zero))]
  have tr:=congrArg (Q.mulVec) back
  rw [Matrix.mulVec_mulVec,both,Matrix.one_mulVec] at tr
  exact tr.symm

def changePairedFrame (Q:SpinRealMatrix) (s:ActualPairSlot):ActualPairSlot :=
  {s with E₁:=Q *ᵥ s.E₁,B₁:=Q *ᵥ s.B₁,magnetic:=Q *ᵥ s.magnetic,c:=Q *ᵥ s.c,
          B_exact:=by rw [s.B_exact];simp [qRaw,Matrix.mulVec_sub,Matrix.mulVec_smul]}

theorem actual_scalar_test_current_transports_in_the_true_rotating_frame
    (Q:SpinRealMatrix)(orth:Q.transpose*Q=1)(oriented:Q.det=1)
    (s:ActualPairSlot)(e X:V3)(b v w:ℝ):
    testCurrent (changePairedFrame Q s) (Q *ᵥ e) (Q *ᵥ X) b v w=Q *ᵥ testCurrent s e X b v w:=by
  unfold testCurrent EStar
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,
    actual_proper_frame_change_transports_the_exact_paired_cross Q orth oriented]
  simp [changePairedFrame,Matrix.mulVec_sub,Matrix.mulVec_smul,ActualPairSlot.t,ActualPairSlot.σ,ActualPairSlot.δ]

theorem actual_normal_scalar_flux_is_invariant_under_the_measured_moving_frame
    (Q:SpinRealMatrix)(orth:Q.transpose*Q=1)(oriented:Q.det=1)
    (s:ActualPairSlot)(e X ν:V3)(b v w:ℝ):
    dot3 (Q *ᵥ ν) (testCurrent (changePairedFrame Q s) (Q *ᵥ e) (Q *ᵥ X) b v w)=
      dot3 ν (testCurrent s e X b v w):=by
  rw [actual_scalar_test_current_transports_in_the_true_rotating_frame Q orth oriented,dot_on_transposed_legs,
    Matrix.mulVec_mulVec,orth,Matrix.one_mulVec]

#print axioms actual_proper_frame_change_transports_the_exact_paired_cross
#print axioms actual_normal_scalar_flux_is_invariant_under_the_measured_moving_frame
end
end EMClassification.Tod3.C30RSeatFlux
