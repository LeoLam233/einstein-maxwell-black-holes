import TOD4_HORIZONTAL_CONTACT_SLOT_R3

/-! Quantitative C30R contact identity. The inputs are the original
four horizontal Maxwell divergence readings, the actual lapse
divergence and the scalar product rule. No sign of q is used. -/
namespace EMClassification.Tod4
open Tod3.PairedGeometry
noncomputable section

def contactJActual (N m S K₂ ζ : ℝ) (c E B P : V3) : ℝ :=
  K₂+(m^2-N^2/2)*sq3 c+sq3 B+(1+m)*S-sq3 P-2*dot3 E P+(2*m/N)*ζ

theorem horizontalMaxwell_divergence_combine
    (N m p j : ℝ) (X c E B E1 B1 : V3)
    (divE divE1 divB1 : ℝ)
    (hMC : B+qRaw p j E1 B1 = m • c)
    (hE : divE = dot3 c (horizontalMagneticDerivative N X E B))
    (hE1 : divE1 = dot3 c (horizontalMagneticDerivative N X E1 B1))
    (hB1 : divB1 = -dot3 c (horizontalElectricDerivative N X E1 B1)) :
    divE + p*divE1+j*divB1 +
      (dot3 (horizontalElectricDerivative N X E1 B1) E1 +
       dot3 (horizontalMagneticDerivative N X E1 B1) B1) =
    -N*m*sq3 c+dot3 (E+pRaw p j E1 B1) (cross3 X c) -
      N*(sq3 E1+sq3 B1)-2*dot3 X (cross3 E1 B1) := by
  have h := (horizontalPotential_curvature_slots N m p j X c E B E1 B1 hMC).2
  have hh := congrArg (dot3 c) h
  rw [hE,hE1,hB1,horizontalCharged_correction_dot]
  simp [dot3,cross3,sq3,smul_eq_mul] at hh ⊢
  linear_combination hh

theorem horizontalContact_divergence_receipt
    (N m S K₂ ζ : ℝ) (E B P c Z dm : V3) (hN : N ≠ 0)
    (divU divNa divFlux : ℝ)
    (hM : dm=N • (E+P)-m • Z)
    (hU : divU = -N*m*sq3 c+dot3 (E+P) Z-N*S-2*ζ)
    (hNa : divNa = N*(K₂-N^2/2*sq3 c+sq3 E+sq3 B+S))
    (hFlux : divFlux = dot3 dm (E+P)+m*divU-divNa) :
    divFlux = -N*contactJActual N m S K₂ ζ c E B P := by
  rw [hFlux,hM,hU,hNa]
  unfold contactJActual
  simp [dot3,sq3,smul_eq_mul]
  field_simp
  ring

theorem contact_r_pos_at_zero (u m r b : ℝ) (X : V3) (hm : 0 < m)
    (hNorm : sq3 X = 2*m*r-u^2/4-b^2) (hr : r=1-u/2)
    (_hU : 0 ≤ u) : 0 < r ∧ u < 2 ∧ sq3 X+b^2 ≤ 2*m*r := by
  have hb := sq_nonneg b
  have hX := norm_sq3_nonneg X
  have hu := sq_nonneg u
  have hle : sq3 X+b^2 ≤ 2*m*r := by linarith only [hNorm,hu]
  have hR : 0 < r := by
    by_contra! hn
    have hbnd : 2*m*r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
    have hu2 : 2 ≤ u := by linarith only [hn,hr]
    have hUs : 4 ≤ u^2 := by nlinarith only [sq_nonneg (u-2),hu2]
    linarith only [hNorm,hX,hb,hbnd,hUs]
  exact ⟨hR,by linarith only [hr,hR],hle⟩

theorem contact_coefficient_strict (u m r : ℝ) (hu : 0 ≤ u) (hm : 0 < m)
    (hr : 0 < r) (hR : r=1-u/2) :
    0 < 1+m-u+2*u/r-2*m/(r*(1+m)) := by
  let A : ℝ := 1+m-u+2*u/r-2*m/(r*(1+m))
  have hp : 0 < r*(1+m) := by positivity
  have hh : r*(1+m)*A = r*m^2+u^2*m/2+r+u*(2-r) := by
    have hm1 : 1+m ≠ 0 := by positivity
    have hr0 : r ≠ 0 := hr.ne'
    unfold A
    field_simp
    rw [hR]
    ring
  have h2 : 0 ≤ 2-r := by linarith only [hR,hu]
  have hz : 0 < r*m^2+u^2*m/2+r+u*(2-r) := by positivity
  have hP : 0 < r*(1+m)*A := by rw [hh]; exact hz
  exact pos_of_mul_pos_right hP hp.le

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.horizontalMaxwell_divergence_combine
#print axioms EMClassification.Tod4.horizontalContact_divergence_receipt
#print axioms EMClassification.Tod4.contact_r_pos_at_zero
#print axioms EMClassification.Tod4.contact_coefficient_strict