import _native_ldh_flux_15.C30RSeatFluxFrameCovariance
import _native_ldh_flux_15.C30RSeatFluxTrueGraphMetric
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford SwitchedFlux PairedGeometry RestHarmonic SpinEnd EMClassification.PairedFlux
open scoped Topology BigOperators Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false


set_option maxHeartbeats 0

/-- Algebraic shift in the coordinate tetrad. The true physical shift and
current are left unchanged on the selected section. Only the cross-product
representation absorbs the orientation sign of the comparison chart. -/
def signedComparisonShift (Q:SpinRealMatrix)(X:V3):V3:=Q.det • (Q *ᵥ X)

theorem each_true_orthogonal_triad_determinant_has_only_the_two_genuine_parities
    (Q:SpinRealMatrix)(ort:Q.transpose*Q=1):Q.det=1 ∨ Q.det= -1:=by
  have p:=congrArg Matrix.det ort
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at p
  have z:(Q.det-1)*(Q.det+1)=0:=by nlinarith only [p]
  exact (mul_eq_zero.mp z).imp (fun h=>by linarith only [h]) (fun h=>by linarith only [h])

theorem every_true_orthogonal_triad_transports_the_same_physical_cross_through_its_signed_comparison_shift
    (Q:SpinRealMatrix)(ort:Q.transpose*Q=1)(x y:V3):
    Q *ᵥ (cross3 x y)=cross3 (signedComparisonShift Q x) (Q *ᵥ y):=by
  obtain pos|neg:=each_true_orthogonal_triad_determinant_has_only_the_two_genuine_parities Q ort
  · simpa only [signedComparisonShift,pos,one_smul] using actual_proper_frame_change_transports_the_exact_paired_cross Q ort pos x y
  · have both:Q*Q.transpose=1:=by
      have id:Q⁻¹=Q.transpose:=Matrix.inv_eq_left_inv ort
      rw [←id,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by rw [neg];norm_num))]
    have cx:cross3 (signedComparisonShift Q x) (Q *ᵥ y)= -(cross3 (Q *ᵥ x) (Q *ᵥ y)):=by
      rw [signedComparisonShift,neg,neg_one_smul]
      ext i;fin_cases i <;> simp [cross3] <;> ring
    have back:Q.transpose *ᵥ cross3 (signedComparisonShift Q x) (Q *ᵥ y)=cross3 x y:=by
      have a(z:V3):dot3 z (Q.transpose *ᵥ cross3 (signedComparisonShift Q x) (Q *ᵥ y))=dot3 z (cross3 x y):=by
        rw [←dot_on_transposed_legs,cx]
        have move (i j:V3):dot3 i (-j)= -dot3 i j:=by simp [dot3];ring
        rw [move,actual_oriented_triple_density_transforms_by_its_own_measured_determinant,neg,neg_one_mul,neg_neg]
      funext i;fin_cases i
      · simpa [dot3] using a ![1,0,0]
      · simpa [dot3] using a ![0,1,0]
      · simpa [dot3] using a ![0,0,1]
    have h:=congrArg Q.mulVec back
    rw [Matrix.mulVec_mulVec,both,Matrix.one_mulVec] at h
    exact h.symm

theorem actual_scalar_current_transports_through_either_orientation_with_the_same_physical_normal
    (Q:SpinRealMatrix)(ort:Q.transpose*Q=1)(s:ActualPairSlot)(e X ν:V3)(b v w:ℝ):
    dot3 (Q *ᵥ ν) (testCurrent (changePairedFrame Q s) (Q *ᵥ e) (signedComparisonShift Q X) b v w)=dot3 ν (testCurrent s e X b v w):=by
  have h:testCurrent (changePairedFrame Q s) (Q *ᵥ e) (signedComparisonShift Q X) b v w=Q *ᵥ testCurrent s e X b v w:=by
    unfold testCurrent EStar
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,
      every_true_orthogonal_triad_transports_the_same_physical_cross_through_its_signed_comparison_shift Q ort]
    simp [changePairedFrame,Matrix.mulVec_sub,Matrix.mulVec_smul,ActualPairSlot.t,ActualPairSlot.σ,ActualPairSlot.δ]
  rw [h,dot_on_transposed_legs,Matrix.mulVec_mulVec,ort,Matrix.one_mulVec]

theorem reversing_the_comparison_covector_preserves_the_actual_optical_graph_and_rates
    (γ h:SpinRealMatrix)(L n:ℝ)(X:V3)(A r:ℝ)
    (G:ActualGraphOnMeasuredOpticalMetric γ h L n X A r):
    ActualGraphOnMeasuredOpticalMetric γ h L n (-X) A r:=by
  obtain ⟨G,V,v,xc,w,wp,opt,raise,bound,g,shift,lapse,pressure,frame⟩:=G.chart
  refine ⟨G,-V,-v,-xc,w,wp,opt,?_,?_,?_,?_,lapse,?_,?_⟩
  · rw [Matrix.mulVec_neg,raise]
  · intro i;simpa using bound i
  · intro i j;simpa using g i j
  · rw [shift,smul_neg]
  · simpa only [dot3,Pi.neg_apply,neg_mul_neg] using pressure
  · rw [frame,Matrix.mulVec_neg]

#print axioms actual_scalar_current_transports_through_either_orientation_with_the_same_physical_normal
#print axioms reversing_the_comparison_covector_preserves_the_actual_optical_graph_and_rates
end
end EMClassification.Tod3.C30RSeatFlux
