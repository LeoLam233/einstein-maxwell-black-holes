import C30RSeatSpin.OriginalPhysicalTheSameOriginalUnitNormalHasItsKillingLapsePaidByItsOwnGraphClockComponentAndInversePressure
import integration_tod3.RestActualMetricProducedFoliationNormal

/-! A finite physical end needs a first-order bound on the old maximal
graph's lapse. It is not necessary to independently extend the unit
normal to the completed corner. The determinant of the original true
spacetime writer has one small Jacobian factor, whereas the spatial
determinant is that of the same old positive graph. -/
namespace EMClassification.Tod3.RestHarmonic
open Matrix Tod4 SpinClifford StationaryTransform StationaryRicci ChartCovariance
open EMClassification.Tod3.C30RSeatFlux
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000

theorem the_same_unit_graph_normal_and_its_true_stationary_vector_read_the_exact_spacetime_to_induced_Gram_determinant_balance
    (A : Matrix Ix4 Ix4 ℝ) (n T : Ix4→ℝ)
    (sym : A.transpose=A) (nz : IsUnit A.det)
    (unit : frameTwoEval A n n= -1)
    (orth : ∀i:Ix3,frameTwoEval A n (eAxis i.succ).ofLp=0) :
    (A.submatrix Fin.succ Fin.succ : Matrix Ix3 Ix3 ℝ).det * (frameTwoEval A n T)^2 =
      (-A.det)*(T 0)^2 := by
  let h : Matrix Ix3 Ix3 ℝ := A.submatrix Fin.succ Fin.succ
  have entry : A⁻¹ 0 0=A.det⁻¹*h.det := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
    change A.det⁻¹*A.adjugate 0 0=_
    rw [Matrix.adjugate_apply,rest_mass_ADM_spatial_minor_reads_same_matrix] <;> rfl
  have product := the_same_registered_unit_graph_normal_measures_the_squared_original_stationary_lapse_by_its_own_inverse_pressure_and_transverse_clock_column A n T sym nz unit orth
  calc
    h.det*(frameTwoEval A n T)^2 = (-A.det)*(-(A⁻¹ 0 0)*(frameTwoEval A n T)^2) := by
      rw [entry]
      field_simp [nz.ne_zero]
    _ = (-A.det)*(T 0)^2 := by rw [product]

theorem the_true_finite_rim_linear_Jacobian_pays_the_same_old_graphs_Killing_lapse_from_its_own_induced_Gram_without_a_separate_normal_trace
    (G J : Matrix Ix4 Ix4 ℝ) (n T : Ix4→ℝ)
    (ρ B c a μ : ℝ) (ρ0 : 0≤ρ) (B0 : 0≤B) (c0 : 0≤c) (a0 : 0≤a) (μ0 : 0<μ)
    (gneg : G.det<0) (gcap : -G.det≤B) (jc : |J.det|≤c*ρ) (tc : |T 0|≤a) :
    let A := J.transpose*G*J
    A.transpose=A → IsUnit A.det →
    frameTwoEval A n n= -1 →
    (∀i:Ix3,frameTwoEval A n (eAxis i.succ).ofLp=0) →
    μ≤(A.submatrix Fin.succ Fin.succ : Matrix Ix3 Ix3 ℝ).det →
    |-frameTwoEval A n T|≤Real.sqrt (B*c^2*a^2/μ)*ρ := by
  intro A sym nz unit orth low
  let N := frameTwoEval A n T
  have Aread : -A.det=(-G.det)*(J.det)^2 := by
    dsimp only [A]
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    ring
  have write : (A.submatrix Fin.succ Fin.succ : Matrix Ix3 Ix3 ℝ).det *N^2=
       (-G.det)*(J.det)^2*(T 0)^2 := by
    rw [←Aread]
    exact the_same_unit_graph_normal_and_its_true_stationary_vector_read_the_exact_spacetime_to_induced_Gram_determinant_balance A n T sym nz unit orth
  have jSq : (J.det)^2≤(c*ρ)^2 := by
    rw [←sq_abs J.det]
    exact pow_le_pow_left₀ (abs_nonneg _) jc 2
  have tSq : (T 0)^2≤a^2 := by
    rw [←sq_abs (T 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) tc 2
  have gj : (-G.det)*(J.det)^2≤B*(c*ρ)^2 :=
    mul_le_mul gcap jSq (sq_nonneg _) B0
  have paid : μ*N^2≤B*(c*ρ)^2*a^2 :=
    (mul_le_mul_of_nonneg_right low (sq_nonneg _)).trans (write.le.trans (mul_le_mul gj tSq (sq_nonneg _) (mul_nonneg B0 (sq_nonneg _))))
  let K := B*c^2*a^2/μ
  have K0 : 0≤K := div_nonneg (mul_nonneg (mul_nonneg B0 (sq_nonneg _)) (sq_nonneg _)) μ0.le
  have price : abs (-N)^2≤(Real.sqrt K*ρ)^2 := by
    rw [sq_abs,neg_sq,mul_pow,Real.sq_sqrt K0]
    calc
      N^2≤B*(c*ρ)^2*a^2/μ := (le_div_iff₀ μ0).mpr (by rwa [mul_comm (N^2) μ])
      _=K*ρ^2 := by dsimp [K]; ring
  exact (sq_le_sq₀ (abs_nonneg (-N)) (mul_nonneg (Real.sqrt_nonneg K) ρ0)).mp price

#print axioms the_same_unit_graph_normal_and_its_true_stationary_vector_read_the_exact_spacetime_to_induced_Gram_determinant_balance
#print axioms the_true_finite_rim_linear_Jacobian_pays_the_same_old_graphs_Killing_lapse_from_its_own_induced_Gram_without_a_separate_normal_trace
end
end EMClassification.Tod3.RestHarmonic
