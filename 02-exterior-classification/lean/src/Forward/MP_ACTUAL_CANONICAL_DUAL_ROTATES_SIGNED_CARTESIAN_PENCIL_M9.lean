import TOD2_NORM_ACTUAL_HODGE_PHASE_COEFFICIENTS_R5
import TOD4_LORENTZ_HODGE_SQUARE_R6
import TOD2_REALIZATION_MP_ACTUAL_PUBLISHED_MODEL_MATCHES_NATIVE_SAME_FIELDS_R9

/-! In the one positively oriented MP Cartesian chart the physical
star of a dyonic rotation is the opposite quarter-turn, with its
actual native metric, including the orientation sign. -/
namespace EMClassification.MPCenters
open Set Function Tod4 Tod3.Recovery
open scoped BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

def actualMPMarkedPencil (P:MPCenters k) (a b:ℝ) : Cov2 :=
  fun z=>a • P.actualMPFullNativeFaraday z+
    b • physicalPointDual (P.actualMPFullNativeMetric z) (P.actualMPFullNativeFaraday z) 1

theorem actual_positive_physical_dual_is_linear_same_metric
    (G F W:FourMatrix) (a b:ℝ) :
    physicalPointDual G (a • F+b • W) 1=
      a • physicalPointDual G F 1+b • physicalPointDual G W 1 := by
  ext i j
  simp only [norm_actual_hodge_same_input_two_form_linear_coefficients,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  ring

theorem mp_actual_same_native_positive_Hodge_rotates_the_dyonic_model
    (P:MPCenters k) (z:E) (a b:ℝ) :
    physicalPointDual (P.actualMPFullNativeMetric z) (P.actualMPMarkedPencil a b z) 1=
      P.actualMPMarkedPencil (-b) a z := by
  let H:=P.actualMPFullNativeH z
  have pos:0<H:=P.actualMPAmbientH_pos _
  let J:FourMatrix:=Matrix.diagonal ![H⁻¹,H,H,H]
  have det:IsUnit J.det:=by
    rw [isUnit_iff_ne_zero]
    simp [J,Matrix.det_diagonal,Fin.prod_univ_succ,pos.ne']
  have metric:P.actualMPFullNativeMetric z=J.transpose*ηLorentzFour*J:=by
    change mpStaticNativeMetric H=_
    have jt:J.transpose=J:=by
      ext i j
      by_cases e : i=j
      · subst j; rfl
      · simp [J,Matrix.transpose_apply,e,Ne.symm e]
    rw [jt]
    simp only [J,ηLorentzFour,mpChartDiagonal,mpStaticNativeMetric,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    refine Fin.cases ?_ (fun s=>?_) i
    · change -(H^2)⁻¹=H⁻¹*(-(1:ℝ)⁻¹^2)*H⁻¹
      simp only [← inv_pow, inv_one, one_pow]
      ring
    · fin_cases s <;> change H^2=H*(1:ℝ)^2*H <;> ring
  have alt (i j:Ix4):P.actualMPFullNativeFaraday z i j= -P.actualMPFullNativeFaraday z j i:=by
    change mpStaticLogElectricFaraday H _ i j= -mpStaticLogElectricFaraday H _ j i
    refine Fin.cases ?_ (fun k=>?_) i
    · refine Fin.cases ?_ (fun l=>?_) j
      · change (0:ℝ) = -0; exact neg_zero.symm
      · change H⁻¹*_ = -(-H⁻¹*_); ring
    · refine Fin.cases ?_ (fun l=>?_) j
      · change -H⁻¹*_ = -(H⁻¹*_); ring
      · change (0:ℝ) = -0; exact neg_zero.symm
  have sq:=physicalPointDual_square_in_real_frame (P.actualMPFullNativeMetric z) (P.actualMPFullNativeFaraday z)
    J 1 (Or.inl rfl) det metric alt
  unfold actualMPMarkedPencil
  rw [actual_positive_physical_dual_is_linear_same_metric,sq]
  simp only [smul_neg,neg_smul,add_comm]

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.actual_positive_physical_dual_is_linear_same_metric
#print axioms EMClassification.MPCenters.mp_actual_same_native_positive_Hodge_rotates_the_dyonic_model
