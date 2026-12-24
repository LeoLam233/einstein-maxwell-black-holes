import integration_tod3.RecoveryActualRoundFieldRecognition
import TOD2_REALIZATION_KN_ACTUAL_DYONIC_PENCIL_NATIVE_POLAR_READ_R5

/-! The inverse-recognition complex form fixes the physical Hodge sign.
Its imaginary part is the actual magnetic native pencil, including
the positive sphere area term. Both real signs survive undoing one
constant electromagnetic rotation. -/
namespace EMClassification.Tod3.Recovery
open Inverse KNConverse
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000

def knActualRoundNativePolarVelocity (θ φ:ℝ) (v:V4):KNModelVelocity:=
   ((v 0,v 1),originalSphereVelocity θ φ (v 2) (v 3))

theorem kn_actual_imaginary_part_of_the_round_inverse_is_the_whole_matching_magnetic_pencil
    (r a c s β:ℝ) (rp:0<r) (v w:V4):
    ((β:ℂ)*(knU r a c)^2*knWedges r a s v w).im =
      β/(sigmaQ r a c)^2*((-2*a*r*c)*wedgeEval (fun y=>y 1) (η a s) v w+
        (r^2-a^2*c^2)*s*wedgeEval (fun y=>y 2) (ξ r a) v w) := by
  have p:sigmaQ r a c≠0:=(sigma_pos rp).ne'
  have e:Complex.normSq (Complex.mk r (a*c))=sigmaQ r a c:=by
    unfold Complex.normSq sigmaQ
    simp
    ring
  unfold knU knWedges
  simp only [pow_two,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.inv_re,Complex.inv_im,e]
  rw [←pow_two]
  field_simp [p]
  ring

theorem kn_actual_two_original_round_Maxwell_components_equal_the_both_native_Faraday_rows_at_any_constant_phase
    (r a θ φ β γ:ℝ) (rp:0<r) (v w:V4):
    let Z:=(β:ℂ)*(knU r a (Real.cos θ))^2*knWedges r a (Real.sin θ) v w
    let n:=originalSpherePoint θ φ
    let u:=knActualRoundNativePolarVelocity θ φ v
    let t:=knActualRoundNativePolarVelocity θ φ w
    Real.cos γ*Z.re+Real.sin γ*Z.im=
      knNativeDyonicPencil a r (β*Real.cos γ) (β*Real.sin γ) n u t ∧
    -(Real.sin γ)*Z.re+Real.cos γ*Z.im=
      knNativeDyonicPencil a r (-(β*Real.sin γ)) (β*Real.cos γ) n u t := by
  intro Z n u t
  have nonzero:knNativeSigma a r (Real.cos θ)≠0:=(sigma_pos rp).ne'
  obtain ⟨el,mag⟩:=kn_native_original_both_pencils_exact_polar_reads a r θ φ (v 0) (v 1) (v 2) (v 3)
    (w 0) (w 1) (w 2) (w 3) nonzero
  have re:Z.re=β*knNativeElectricPencil a r n u t:=by
    rw [show Z.re=_ from exact_real_kn_field (a:=a) (c:=Real.cos θ) (s:=Real.sin θ) (β:=β) rp v w]
    rw [show knNativeElectricPencil a r n u t=_ from el]
    simp only [wedgeEval,η,ξ,sigmaQ,knNativeSigma]
    ring
  have im:Z.im=β*knNativeMagneticPencil a r n u t:=by
    rw [show Z.im=_ from kn_actual_imaginary_part_of_the_round_inverse_is_the_whole_matching_magnetic_pencil r a _ _ β rp v w]
    rw [show knNativeMagneticPencil a r n u t=_ from mag]
    simp only [wedgeEval,η,ξ,sigmaQ,knNativeSigma]
    ring
  rw [re,im]
  simp only [knNativeDyonicPencil,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  constructor <;> ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_two_original_round_Maxwell_components_equal_the_both_native_Faraday_rows_at_any_constant_phase
