import integration_tod3.PairedFluxResidual

/-! C30R L4773–4786. Assemble both actual branches of the local scalar
identity with the exact weak divergence density read by the chart
maximum. The input jets are of the same v,w,t and field. -/
namespace EMClassification.Tod3.PairedGeometry

noncomputable section

def normalProductDiv (v : ℝ) (dv F : V3) (dF : ℝ) : ℝ :=
  2*v*dot3 dv F+v^2*dF

def switchedDivergence (S : ActualPairSlot) (E X dt dv dw : V3)
    (b v w divStar divZ : ℝ) : ℝ :=
  let W := v^2+w^2
  let A := v^2-w^2
  let dW := (2*v) • dv+(2*w) • dw
  let dA := (2*v) • dv-(2*w) • dw
  (if S.t*W≤A then 2*(dot3 dA (EStar S E b)+A*divStar)
    else 2*(dot3 (W • dt+S.t • dW) (EStar S E b)+S.t*W*divStar))-
      (dot3 dW (cross3 X S.c)+W*divZ)

theorem actual_scalar_local_identity (S : ActualPairSlot) (E X db dt dv dw : V3)
    (b v w divE divc divZ : ℝ)
    (Wpos : 0<v^2+w^2) (W : sq3 X+b^2=S.W₀)
    (db_eq : db=(-S.n) • S.magnetic-cross3 X E)
    (dE : divE=dot3 S.c db) (dc : divc=0) :
    let divStar := divE-(dot3 db S.c+b*divc)/2
    4*(sq3 dv+sq3 dw)+halfScalarCurvature S E X b divZ*(v^2+w^2) =
        switchedDivergence S E X dt dv dw b v w divStar divZ+
          Ractual S E X dt b v w dv dw := by
  let divStar := divE-(dot3 db S.c+b*divc)/2
  let R := halfScalarCurvature S E X b divZ
  change 4*(sq3 dv+sq3 dw)+R*(v^2+w^2)=_
  have ⟨s1,s2⟩ := actual_signed_field_energies S E X db b divE divc divZ W db_eq dE dc
  change hField R (EPlus S E X b) (divStar-divZ/2)=S.H 1 at s1
  change hField R (negEMinus S E X b) (-divStar-divZ/2)=S.H (-1) at s2
  have c := actual_common_field_energy S E X dt b R divStar divZ s1 s2
  change _ = switchedDivergence S E X dt dv dw b v w divStar divZ+Ractual S E X dt b v w dv dw
  unfold Ractual switchedDivergence scalarGradError
  dsimp only
  by_cases z : S.t*(v^2+w^2)≤v^2-w^2
  · have vId := actual_scalar_test_energy R v (divStar-divZ/2) dv (EPlus S E X b)
    have wId := actual_scalar_test_energy R w (-divStar-divZ/2) dw (negEMinus S E X b)
    rw [s1] at vId
    rw [s2] at wId
    have sumH := actual_weighted_affine_H S Wpos
    have flu :
        2*(2*v*dot3 dv (EPlus S E X b)+v^2*(divStar-divZ/2))+
        2*(2*w*dot3 dw (negEMinus S E X b)+w^2*(-divStar-divZ/2)) =
        2*(dot3 ((2*v) • dv-(2*w) • dw) (EStar S E b)+(v^2-w^2)*divStar)-
        (dot3 ((2*v) • dv+(2*w) • dw) (cross3 X S.c)+(v^2+w^2)*divZ) := by
      unfold EPlus negEMinus dot3
      simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul]
      ring
    simp only [z, ite_true]
    linarith only [vId,wId,sumH,flu]
  · let dY := S.t*divStar+dot3 dt (EStar S E b)-divZ/2
    have vId := actual_scalar_test_energy R v dY dv (commonY S E X b)
    have wId := actual_scalar_test_energy R w dY dw (commonY S E X b)
    change hField R (commonY S E X b) dY=sourceG S (EStar S E b) dt at c
    rw [c] at vId wId
    have flu :
        2*(2*v*dot3 dv (commonY S E X b)+v^2*dY)+
        2*(2*w*dot3 dw (commonY S E X b)+w^2*dY) =
        2*(dot3 ((v^2+w^2) • dt+S.t • ((2*v) • dv+(2*w) • dw)) (EStar S E b)+S.t*(v^2+w^2)*divStar)-
        (dot3 ((2*v) • dv+(2*w) • dw) (cross3 X S.c)+(v^2+w^2)*divZ) := by
      unfold commonY dY dot3
      simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
      ring
    simp only [z, ite_false]
    linarith only [vId,wId,flu]

#print axioms actual_scalar_local_identity

end
end EMClassification.Tod3.PairedGeometry
