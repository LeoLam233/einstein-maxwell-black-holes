import integration_tod3.PairedFluxTracefree

/-! C30R L3259–3343, L3395–3415. Exact oriented frame algebra for
the upstream horizontal field and contact equations. E,B,E1,B1 and
their four potential derivatives use one orientation. This block
does not assert existence of a horizontally maximal section. -/
namespace EMClassification.Tod4
open Tod3.PairedGeometry
noncomputable section

def horizontalElectricDerivative (N : ℝ) (X E B : V3) : V3 :=
  (-N) • E + cross3 X B

def horizontalMagneticDerivative (N : ℝ) (X E B : V3) : V3 :=
  (-N) • B - cross3 X E

theorem horizontalCross3_add (X V W : V3) :
    cross3 X (V+W) = cross3 X V + cross3 X W := by
  funext i
  fin_cases i <;> simp [cross3] <;> ring

theorem horizontalCross3_smul (X V : V3) (u : ℝ) :
    cross3 X (u • V) = u • cross3 X V := by
  funext i
  fin_cases i <;> simp [cross3,smul_eq_mul] <;> ring

theorem horizontalPotential_curvature_slots
    (N m p j : ℝ) (X c E B E1 B1 : V3)
    (hMC : B+qRaw p j E1 B1 = m • c) :
    -horizontalElectricDerivative N X E B - p • horizontalElectricDerivative N X E1 B1
          - j • horizontalMagneticDerivative N X E1 B1 =
      N • (E+pRaw p j E1 B1) - m • cross3 X c ∧
    horizontalMagneticDerivative N X E B + p • horizontalMagneticDerivative N X E1 B1
          - j • horizontalElectricDerivative N X E1 B1 =
      (-(N*m)) • c - cross3 X (E+pRaw p j E1 B1) := by
  have hC := congrArg (cross3 X) hMC
  rw [horizontalCross3_add,horizontalCross3_smul] at hC
  constructor <;> funext i
  · have h := congrFun hC i
    fin_cases i <;>
      simp [horizontalElectricDerivative,horizontalMagneticDerivative,pRaw,qRaw,cross3,Matrix.vecHead,Matrix.vecTail,smul_eq_mul] at h ⊢ <;>
      linear_combination -h
  · have h := congrFun hMC i
    fin_cases i <;>
      simp [horizontalElectricDerivative,horizontalMagneticDerivative,pRaw,qRaw,cross3,Matrix.vecHead,Matrix.vecTail,smul_eq_mul] at h ⊢ <;>
      linear_combination (-N)*h

theorem horizontalLapse_derivative_slots
    (N A b p j : ℝ) (X c E B E1 B1 KX dN DX : V3) (hN : N ≠ 0)
    (hDX : DX = cross3 X (b • E - A • B - qRaw p j E1 B1) - N • KX -
      (N^2/2) • cross3 X c)
    (hNorm : N • dN - DX =
      A • horizontalElectricDerivative N X E B + b • horizontalMagneticDerivative N X E B +
      p • horizontalElectricDerivative N X E1 B1 + j • horizontalMagneticDerivative N X E1 B1) :
    dN = -KX - A • E - b • B - pRaw p j E1 B1 - (N/2) • cross3 X c := by
  funext i
  have hh := congrFun hNorm i
  rw [hDX] at hh
  apply (mul_left_cancel₀ hN)
  fin_cases i <;>
    simp [horizontalElectricDerivative,horizontalMagneticDerivative,qRaw,cross3,
      Matrix.vecHead,Matrix.vecTail,smul_eq_mul] at hh
  · change N*dN 0 = N*(-KX 0-A*E 0-b*B 0-(p*E1 0+j*B1 0)-N/2*(X 1*c 2-X 2*c 1))
    linear_combination hh
  · change N*dN 1 = N*(-KX 1-A*E 1-b*B 1-(p*E1 1+j*B1 1)-N/2*(X 2*c 0-X 0*c 2))
    linear_combination hh
  · change N*dN 2 = N*(-KX 2-A*E 2-b*B 2-(p*E1 2+j*B1 2)-N/2*(X 0*c 1-X 1*c 0))
    linear_combination hh

theorem horizontalContact_flux_slots
    (N m A b p j : ℝ) (Z E B E1 B1 KX dN dm dq acc : V3) (hN : N ≠ 0)
    (hdm : dm = N • (E+pRaw p j E1 B1) - m • Z)
    (hdN : dN = -KX-A • E-b • B-pRaw p j E1 B1-(N/2) • Z)
    (hdq : dq = (2*m) • dm - (2*N) • dN)
    (hAcc : acc = N⁻¹ • dN+Z) :
    let q := m^2-N^2
    let r := m+A
    (2*N)⁻¹ • (dq+(2*q) • Z) = m • (E+pRaw p j E1 B1)-N • acc ∧
    (2*N)⁻¹ • dq =
      r • E+(1+m) • pRaw p j E1 B1+KX+b • B+(N/2-m^2/N) • Z := by
  dsimp only
  constructor <;> rw [hdq,hdm,hdN]
  · rw [hAcc,hdN]
    funext i
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul]
    field_simp
    ring
  · funext i
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul]
    field_simp
    ring

theorem horizontalCharged_correction_dot
    (N : ℝ) (X E B : V3) :
    dot3 (horizontalElectricDerivative N X E B) E +
    dot3 (horizontalMagneticDerivative N X E B) B =
      -N*(sq3 E+sq3 B)-2*dot3 X (cross3 E B) := by
  simp [horizontalElectricDerivative,horizontalMagneticDerivative,cross3,sq3,dot3,smul_eq_mul]
  ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.horizontalPotential_curvature_slots
#print axioms EMClassification.Tod4.horizontalLapse_derivative_slots
#print axioms EMClassification.Tod4.horizontalContact_flux_slots
#print axioms EMClassification.Tod4.horizontalCharged_correction_dot