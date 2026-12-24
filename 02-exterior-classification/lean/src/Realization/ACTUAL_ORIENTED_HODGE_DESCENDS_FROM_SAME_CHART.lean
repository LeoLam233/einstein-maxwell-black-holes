
import TOD4_HODGE_ALL_SLOT_COVARIANCE_R2

/-! A true orientation-preserving comparison in an alternate
physical chart determines the Hodge dual in the original chart. -/
namespace EMClassification.ConverseGlue
open Set Function Matrix Tod4
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1470000
local notation "Mat4" => Matrix Ix4 Ix4 ℝ

theorem original_actual_positive_frame_identifies_native_Hodge
    (g F B g' F' B' J:Mat4) (L:g.det<0) (L':g'.det<0) (P:0<J.det)
    (G:g'=J.transpose*g*J) (c:F'=J.transpose*F*J) (d:B'=J.transpose*B*J)
    (H:physicalPointDual g' F' 1=B') :
    physicalPointDual g F 1=B := by
  have D:IsUnit J.det:=isUnit_iff_ne_zero.mpr P.ne'
  have E:IsUnit J.transpose.det:=by rw [Matrix.det_transpose]; exact D
  have cov:=physicalPointDual_covariant g g' F F' J 1 1
    (Or.inl rfl) (Or.inl rfl) L L' G c (by simpa only [one_mul] using P)
  have V : J.transpose*physicalPointDual g F 1*J=J.transpose*B*J:=cov.symm.trans (H.trans d)
  have R (A:Mat4):(J.transpose)⁻¹*(J.transpose*A*J)*J⁻¹=A:=by
    calc
      _=(J.transpose)⁻¹*J.transpose*A*(J*J⁻¹):=by noncomm_ring
      _=_:=by rw [Matrix.nonsing_inv_mul _ E,Matrix.mul_nonsing_inv _ D,one_mul,mul_one]
  exact (R (physicalPointDual g F 1)).symm.trans
    ((congrArg (fun A:Mat4=>(J.transpose)⁻¹*A*J⁻¹) V).trans (R B))

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_positive_frame_identifies_native_Hodge
