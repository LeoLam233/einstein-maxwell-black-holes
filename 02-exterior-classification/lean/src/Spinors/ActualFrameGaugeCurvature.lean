import integration_tod3.SpinActualFrameConnectionSkew
import Mathlib.Tactic.NoncommRing

/-! The frame gauge curvature identity retains the actual slots of
the original metric connection. This algebraic leaf is consumed
only after the product and mixed derivative germs for P and F. -/
namespace EMClassification.Tod3.SpinClifford
noncomputable section

abbrev SpinFrameMat := Matrix (Fin 3) (Fin 3) ℝ

theorem actual_spin_dual_frame_derivative
    (P F dP dF : SpinFrameMat) (inv : F*P=1) (eq : dP*F+P*dF=0) :
    dF= -(F*dP*F) := by
  have h := congrArg (fun M : SpinFrameMat=>F*M) eq
  have j : F*(P*dF)=dF := by rw [←Matrix.mul_assoc,inv,Matrix.one_mul]
  rw [Matrix.mul_add,Matrix.mul_zero,j,←Matrix.mul_assoc] at h
  calc
    dF = (F*dP*F+dF)-(F*dP*F) := by abel
    _ = -(F*dP*F) := by rw [h,zero_sub]

theorem actual_spin_frame_curvature_gauge
    (P F Γi Γj Pi Pj Fi Fj Dij Dji Pij Pji : SpinFrameMat)
    (inv : F*P=1) (mixed : Pij=Pji)
    (fi : Fi= -(F*Pi*F)) (fj : Fj= -(F*Pj*F)) :
    ((Pi*Γj+P*Dij-Pij)*F+(P*Γj-Pj)*Fi)-
      ((Pj*Γi+P*Dji-Pji)*F+(P*Γi-Pi)*Fj)+
        (((P*Γi-Pi)*F)*((P*Γj-Pj)*F)-
          ((P*Γj-Pj)*F)*((P*Γi-Pi)*F)) =
      P*(Dij-Dji+Γi*Γj-Γj*Γi)*F := by
  let Qi := P*Γi-Pi
  let Qj := P*Γj-Pj
  have qi : Pi+Qi=P*Γi := by unfold Qi; abel
  have qj : Pj+Qj=P*Γj := by unfold Qj; abel
  have PiQ : F*(Pi+Qi)=Γi := by rw [qi,←Matrix.mul_assoc,inv,Matrix.one_mul]
  have PjQ : F*(Pj+Qj)=Γj := by rw [qj,←Matrix.mul_assoc,inv,Matrix.one_mul]
  calc
    _ = (Pi*Γj-Pj*Γi+P*(Dij-Dji))*F+
        Qi*(F*(Pj+Qj))*F-Qj*(F*(Pi+Qi))*F := by
      rw [fi,fj,mixed]
      change ((Pi*Γj+P*Dij-Pji)*F+Qj* -(F*Pi*F))-
        ((Pj*Γi+P*Dji-Pji)*F+Qi* -(F*Pj*F))+
        ((Qi*F)*(Qj*F)-(Qj*F)*(Qi*F))=_
      noncomm_ring
    _ = (P*(Dij-Dji)+(Pi+Qi)*Γj-(Pj+Qj)*Γi)*F := by
      rw [PiQ,PjQ]
      noncomm_ring
    _ = _ := by rw [qi,qj]; noncomm_ring

#print axioms actual_spin_dual_frame_derivative
#print axioms actual_spin_frame_curvature_gauge
end
end EMClassification.Tod3.SpinClifford
