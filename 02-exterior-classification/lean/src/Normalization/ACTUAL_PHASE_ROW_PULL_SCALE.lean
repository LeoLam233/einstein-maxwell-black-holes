import TOD2_NORM_ACTUAL_FLOWBOX_CONTRACTION_TRANSPORT_R7

/-! Under the single fixed time rescaling of the original
stationary chart the true time row uses precisely one
factor a⁻¹. This applies to metric, Faraday and dual rows. -/
namespace EMClassification
open Set Filter Function Matrix Tod4
open scoped Matrix BigOperators Topology
noncomputable section
set_option maxRecDepth 4390
set_option maxHeartbeats 2050000
local notation "V4" => SpaceTimeModel

theorem norm_actual_phase_scaled_time_row_pull
    (P : V4→V4) (G G' : Cov2) (z : V4) (a : ℝ)
    (gen : fderiv ℝ P z (eAxis 0)=a⁻¹ • eAxis 0)
    (matrix : let J := fluxTransferMatrix (fderiv ℝ P z)
      G' z=Jᵀ*G (P z)*J) :
    chartB G' z (eAxis 0)=
      a⁻¹ • sectionPullOne P (fun w=>chartB G w (eAxis 0)) z := by
  have eq := norm_chart_time_contraction_from_actual_matrix P (fun _=>a⁻¹ • eAxis 0)
    G' G z gen matrix
  rw [eq]
  apply ContinuousLinearMap.ext
  intro u
  change chartB G (P z) (a⁻¹ • eAxis 0) (fderiv ℝ P z u)=
    a⁻¹*chartB G (P z) (eAxis 0) (fderiv ℝ P z u)
  rw [map_smul]
  rfl

theorem norm_actual_phase_scaled_electric_and_magnetic_rows
    (P : V4→V4) (G F G' F' : Cov2) (z : V4) (a s : ℝ)
    (gen : fderiv ℝ P z (eAxis 0)=a⁻¹ • eAxis 0)
    (sgn : s=1∨s= -1)
    (orientation : 0<s*(fluxTransferMatrix (fderiv ℝ P z)).det)
    (det : (G (P z)).det<0)
    (g' : G' z=(fluxTransferMatrix (fderiv ℝ P z))ᵀ*G (P z)*fluxTransferMatrix (fderiv ℝ P z))
    (f' : F' z=(fluxTransferMatrix (fderiv ℝ P z))ᵀ*F (P z)*fluxTransferMatrix (fderiv ℝ P z)) :
    chartB F' z (eAxis 0)=a⁻¹ • sectionPullOne P (fun w=>chartB F w (eAxis 0)) z ∧
    chartB (writtenFixedHodge G' F' 1) z (eAxis 0)=
      (s*a⁻¹) • sectionPullOne P (fun w=>chartB (writtenFixedHodge G F 1) w (eAxis 0)) z := by
  let J := fluxTransferMatrix (fderiv ℝ P z)
  have r : (J.det)^2>0 := sq_pos_of_ne_zero (fun e=>by
    have v := orientation
    change 0<s*J.det at v
    rw [e,mul_zero] at v
    exact (lt_irrefl 0) v)
  have det' : (G' z).det<0 := by
    rw [g',Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    change J.det*(G (P z)).det*J.det<0
    rw [show J.det*(G (P z)).det*J.det=(G (P z)).det*(J.det)^2 by ring]
    exact mul_neg_of_neg_of_pos det r
  have Fd : writtenFixedHodge G' F' 1 z=Jᵀ*writtenFixedHodge G F s (P z)*J := by
    rw [writtenFixedHodge_eq_physical G' F' 1 z,writtenFixedHodge_eq_physical G F s (P z)]
    exact physicalPointDual_covariant (G (P z)) (G' z) (F (P z)) (F' z) J 1 s
      (Or.inl rfl) sgn det det' g' f' (by simpa only [one_mul] using orientation)
  refine ⟨norm_actual_phase_scaled_time_row_pull P F F' z a gen f',?_⟩
  have q := norm_actual_phase_scaled_time_row_pull P (writtenFixedHodge G F s)
    (writtenFixedHodge G' F' 1) z a gen Fd
  rw [q]
  apply ContinuousLinearMap.ext
  intro u
  change a⁻¹*chartB (writtenFixedHodge G F s) (P z) (eAxis 0) (fderiv ℝ P z u)=
    (s*a⁻¹)*chartB (writtenFixedHodge G F 1) (P z) (eAxis 0) (fderiv ℝ P z u)
  rw [chartB_argLeftAxis,chartB_argLeftAxis]
  simp only [writtenFixedHodge,one_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end EMClassification
#print axioms EMClassification.norm_actual_phase_scaled_time_row_pull
#print axioms EMClassification.norm_actual_phase_scaled_electric_and_magnetic_rows
