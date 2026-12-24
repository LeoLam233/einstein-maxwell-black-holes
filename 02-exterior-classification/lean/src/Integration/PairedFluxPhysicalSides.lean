import integration_tod3.PairedFluxActualVector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! C30R L4576–4615. Consume the true curvature and Maxwell divergence
rows of a single normalized horizontal frame with p=-A, rather than
postulating nonnegative fields on the two copies. -/
namespace EMClassification.Tod3.PairedGeometry

noncomputable section

def EPlus (S : ActualPairSlot) (E X : V3) (b : ℝ) : V3 :=
  EStar S E b-(1/2 : ℝ) • cross3 X S.c
def negEMinus (S : ActualPairSlot) (E X : V3) (b : ℝ) : V3 :=
  -EStar S E b-(1/2 : ℝ) • cross3 X S.c
def commonY (S : ActualPairSlot) (E X : V3) (b : ℝ) : V3 :=
  S.t • EStar S E b-(1/2 : ℝ) • cross3 X S.c

def halfScalarCurvature (S : ActualPairSlot) (E X : V3) (b divZ : ℝ) : ℝ :=
  sq3 E+sq3 S.magnetic+sq3 S.E₁+sq3 S.B₁+S.K₂/2-divZ-
    (S.n^2*sq3 S.c+(dot3 X S.c)^2)/4+
      dot3 ((-S.p) • S.magnetic+qRaw S.a S.j S.E₁ S.B₁-b • E) S.c

def hField (Rh₂ : ℝ) (F : V3) (divF : ℝ) : ℝ := Rh₂-sq3 F-2*divF

set_option maxHeartbeats 1200000 in
theorem actual_signed_field_energies (S : ActualPairSlot) (E X db : V3)
    (b divE divc divZ : ℝ)
    (W : sq3 X+b^2=S.W₀)
    (db_eq : db=(-S.n) • S.magnetic-cross3 X E)
    (dE : divE=dot3 S.c db) (dc : divc=0) :
    let divStar := divE-(dot3 db S.c + b*divc)/2
    hField (halfScalarCurvature S E X b divZ) (EPlus S E X b) (divStar-divZ/2)=S.H 1 ∧
    hField (halfScalarCurvature S E X b divZ) (negEMinus S E X b) (-divStar-divZ/2)=S.H (-1) := by
  dsimp only
  rw [dE,dc,db_eq]
  have w := congrArg (fun a : ℝ => a*sq3 S.c) W
  have v := cross3_Lagrange X S.c
  constructor <;>
    simp [hField,halfScalarCurvature,EPlus,negEMinus,EStar,ActualPairSlot.H,physicalH,
      dot3,sq3,cross3,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,Pi.neg_apply] <;>
    (unfold sq3 dot3 at w v; unfold cross3 at v; simp at v; linear_combination -w/4-v/4)

theorem actual_common_field_energy (S : ActualPairSlot) (E X dt : V3)
    (b R divStar divZ : ℝ)
    (p : hField R (EPlus S E X b) (divStar-divZ/2)=S.H 1)
    (m : hField R (negEMinus S E X b) (-divStar-divZ/2)=S.H (-1)) :
    hField R (commonY S E X b) (S.t*divStar+dot3 dt (EStar S E b)-divZ/2)=
      sourceG S (EStar S E b) dt := by
  have aff : S.H S.t=(1+S.t)/2*S.H 1+(1-S.t)/2*S.H (-1) := by
    unfold ActualPairSlot.H physicalH dot3
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  rw [sourceG,aff,←p,←m]
  unfold hField commonY EPlus negEMinus
  simp only [sq3,dot3,Pi.smul_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul]
  ring

theorem actual_scalar_test_energy (R v divF : ℝ) (dv F : V3) :
    4*sq3 dv+R*v^2 =
      sq3 ((2:ℝ) • dv-v • F)+v^2*hField R F divF+
      2*(2*v*dot3 dv F+v^2*divF) := by
  simp [hField,sq3,dot3,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem actual_weighted_affine_H (S : ActualPairSlot) {v w : ℝ} (W : 0<v^2+w^2) :
    v^2*S.H 1+w^2*S.H (-1) = (v^2+w^2)*S.H ((v^2-w^2)/(v^2+w^2)) := by
  unfold ActualPairSlot.H physicalH dot3
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  field_simp [W.ne']
  ring

#print axioms actual_signed_field_energies
#print axioms actual_common_field_energy
#print axioms actual_scalar_test_energy
#print axioms actual_weighted_affine_H

end
end EMClassification.Tod3.PairedGeometry
