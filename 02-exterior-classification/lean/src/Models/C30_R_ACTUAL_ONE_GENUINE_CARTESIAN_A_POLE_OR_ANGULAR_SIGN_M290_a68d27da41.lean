import TOD2_FORWARD_KN_ACTUAL_THE_ENTIRE_ORIGINAL_ROUND_EXTERIOR_READS_ITS_PHYSICAL_IMAGINARY_ERNST_HEIGHT_FROM_ONE_SOURCE_GAUSS_ROTATION_AND_THE_SAME_CARTESIAN_SHIFT_WITH_NO_SPHERICAL_AXIS_EXCEPTIONS_M85
import TOD2_C30R_ACTUAL_ONE_GENUINE_EUCLIDEAN_DEVELOPMENT_AND_THE_ORIGINAL_EINSTEIN_MAXWELL_CELL_FORCE_THE_FULL_NON_MP_LOGARITHMIC_HESSIAN_WITHOUT_MOVING_A_SPINOR_OR_FRAME_TO_THIS_CHART_M242

/-! The squared lengths of the true metric shift and magnetic Ernst scalar use complementary projections of one Euclidean axis. Their sum fixes the physical Kerr parameter in any shell chart, including an equator, an axis, and an originally negatively oriented reader. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 PairedGeometry SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000

theorem kn_actual_a_single_actual_Gauss_and_metric_read_on_the_intrinsic_round_exterior_pays_its_full_dimensional_Kerr_Newman_parameter_identity_before_choosing_any_hemisphere_or_end_chart_orientation
    (J h:SpinRealMatrix) (ξ v r:Tangent) (ρ μ b β d:ℝ)
    (mp:0<μ) (rp:0<ρ) (rad:sq3 r=ρ^2)
    (sy:∀i j,h i j=h j i) (pos:∀w:Tangent,w≠0→0<spinPhysicalQuadratic h w)
    (gram:J.transpose*h*J=(μ^2/ρ^2) • (1:SpinRealMatrix))
    (mixed:J.transpose *ᵥ ξ=(μ^2/ρ^2) • cross3 v r)
    (height:b^2=(μ*dot3 v (ρ⁻¹ • r))^2)
    (book:b^2+sq3 ((actualSpinFrame h).transpose *ᵥ ξ)=1-β^2-d^2):
    sq3 ((actualSpinFrame h).transpose *ᵥ ξ)=μ^2/ρ^2*sq3 (cross3 v r) ∧
    μ^2*sq3 v=1-β^2-d^2 ∧
      (μ*d)^2+(μ^2)^2*sq3 v+(μ*β)^2=μ^2:=by
  let k:=μ^2/ρ^2
  let w:=cross3 v r
  have kp:0<k:=div_pos (sq_pos_of_pos mp) (sq_pos_of_pos rp)
  have jt:IsUnit J.transpose.det:=by
    rw [Matrix.det_transpose]
    apply isUnit_iff_ne_zero.mpr
    intro z
    have eq:=congrArg Matrix.det gram
    change (J.transpose*h*J).det=(k • (1:SpinRealMatrix)).det at eq
    rw [Matrix.det_mul,z,mul_zero,Matrix.det_smul,Matrix.det_one,mul_one] at eq
    exact (pow_ne_zero _ kp.ne') eq.symm
  have low:h *ᵥ (J *ᵥ w)=ξ:=by
    have q:J.transpose *ᵥ (h *ᵥ (J *ᵥ w))=J.transpose *ᵥ ξ:=by
      calc
        _=(J.transpose*h*J) *ᵥ w:=by rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
        _=k • w:=by rw [gram,Matrix.smul_mulVec,Matrix.one_mulVec]
        _=J.transpose *ᵥ ξ:=mixed.symm
    have cancel(z:Tangent):J.transpose⁻¹ *ᵥ (J.transpose *ᵥ z)=z:=by
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ jt,Matrix.one_mulVec]
    exact ((cancel _).symm.trans (congrArg (fun y:Tangent=>J.transpose⁻¹ *ᵥ y) q)).trans (cancel _)
  have high:h⁻¹ *ᵥ ξ=J *ᵥ w:=by
    conv_lhs=>rw [←low,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (actual_native_spin_h_det_unit h sy pos),Matrix.one_mulVec]
  have frame:sq3 ((actualSpinFrame h).transpose *ᵥ ξ)=k*sq3 w:=by
    calc
      _=∑i:Ix3,(h⁻¹ *ᵥ ξ) i*ξ i:=actual_recovery_same_g_inverse_pair_reads_true_frame h ξ ξ sy pos
      _=dot3 (J *ᵥ w) ξ:=by rw [high];simp only [Fin.sum_univ_three,dot3]
      _=dot3 w (J.transpose *ᵥ ξ):=by
        simp only [dot3,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fin.sum_univ_three];ring
      _=k*sq3 w:=by rw [mixed];simp [dot3,sq3,Pi.smul_apply,smul_eq_mul,k,w];ring
  have lagrange:sq3 (cross3 v r)+dot3 v r^2=sq3 v*sq3 r:=by
    simp [cross3,sq3,dot3];ring
  have pair:dot3 v (ρ⁻¹ • r)=ρ⁻¹*dot3 v r:=by simp [dot3,Pi.smul_apply,smul_eq_mul];ring
  have total:μ^2*sq3 v=1-β^2-d^2:=by
    calc
      _=k*(sq3 w+(dot3 v r)^2):=by
        change μ^2*sq3 v=(μ^2/ρ^2)*(sq3 (cross3 v r)+(dot3 v r)^2)
        rw [lagrange,rad]
        field_simp [rp.ne']
      _=(μ*dot3 v (ρ⁻¹ • r))^2+k*sq3 w:=by rw [pair];dsimp only [k];field_simp [rp.ne'];ring
      _=1-β^2-d^2:=by rw [←height,←frame];exact book
  refine ⟨frame,total,?_⟩
  calc
    _=μ^2*(d^2+μ^2*sq3 v+β^2):=by ring
    _=μ^2:=by rw [total];ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_single_actual_Gauss_and_metric_read_on_the_intrinsic_round_exterior_pays_its_full_dimensional_Kerr_Newman_parameter_identity_before_choosing_any_hemisphere_or_end_chart_orientation
