import integration_tod3.RestActualOuterHeightNewtonRate
import TOD4_GRAPH_ACTUAL_OUTER_LOG_SHIFT_L2_SAME_CARTESIAN_R2

open Set Filter Function
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.RestNewton
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- The logarithmic losses allowed in the C30R distinguished
cylinder still leave the paper's exact supercritical exponent
10/3 and do not force a stronger log-free Cartesian jet. -/
theorem actualGraph_outer_log_power_absorbs_sixth_radial_gain (n : ℕ) :
    ∃ A≥0,∀ r : ℝ,1≤r→
      (1+Real.log r)^n*r^(-(7/2):ℝ)≤A*r^(-(10/3):ℝ) := by
  let ε : ℝ := 1/(6*((n:ℝ)+1))
  have D : 0<(n:ℝ)+1 := by positivity
  have ε0 : 0<ε := div_pos zero_lt_one (mul_pos (by norm_num) D)
  refine ⟨(1+ε⁻¹)^n,by positivity,?_⟩
  intro r R
  have r0 : 0<r := zero_lt_one.trans_le R
  have E : 0<r^ε := Real.rpow_pos_of_pos r0 _
  have L := Real.log_le_sub_one_of_pos E
  rw [Real.log_rpow r0] at L
  have B : 1≤r^ε := Real.one_le_rpow R ε0.le
  have F : Real.log r≤ε⁻¹*r^ε := by
    rw [mul_comm,←div_eq_mul_inv]
    apply (le_div_iff₀ ε0).mpr
    linarith only [L]
  have H : 1+Real.log r≤(1+ε⁻¹)*r^ε := by
    rw [add_mul,one_mul]
    linarith only [B,F]
  have hlog : 0≤1+Real.log r := by linarith only [Real.log_nonneg R]
  have T := pow_le_pow_left₀ hlog H n
  have exp : ε*(n:ℝ)≤1/6 := by
    have A' : ε*((n:ℝ)+1)=1/6 := by
      dsimp only [ε]
      field_simp [D.ne']
    linarith only [A',ε0]
  have U : (r^ε)^n=r^(ε*(n:ℝ)) := by rw [←Real.rpow_natCast,←Real.rpow_mul r0.le]
  rw [mul_pow,U] at T
  have V : 0≤(1+ε⁻¹)^n := by positivity
  calc
    _ ≤ ((1+ε⁻¹)^n*r^(ε*(n:ℝ)))*r^(-(7/2):ℝ) :=
      mul_le_mul_of_nonneg_right T (Real.rpow_nonneg r0.le _)
    _ = (1+ε⁻¹)^n*r^(ε*(n:ℝ)-(7/2)) := by
      rw [mul_assoc,←Real.rpow_add r0]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le R (by linarith only [exp])) V

theorem actualGraph_outer_Newton_same_height_from_log_source
    (v : SpaceModel→ℝ) (S R B : ℝ) (R1 : 1≤R) (SR : S<R) (B0 : 0≤B)
    (n : ℕ) (vS : ContDiffOn ℝ ∞ v {x : SpaceModel|S<‖x‖})
    (vJ : RestActualExteriorFirstJetRate v (1/2:ℝ))
    (src : ∀ x : SpaceModel,2*R<‖x‖→
      |graphCoreLaplacian v x|≤B*((1+Real.log ‖x‖)^n*‖x‖^(-(7/2):ℝ))) :
    let μ := actualRestCriticalCoefficient (restOuterFilledTail R v)
    ∃ K≥0,∀ x,2*R<‖x‖→
      |v x-μ*‖x‖⁻¹|≤K*‖x‖^(-(4/3:ℝ)) ∧
      ∀ i : Ix3,|graphDir (endUnitAxis i) v x+μ*‖x‖^(-3:ℝ)*x i|≤K*‖x‖^(-(7/3:ℝ)) := by
  obtain ⟨A,A0,H⟩ := actualGraph_outer_log_power_absorbs_sixth_radial_gain n
  apply actual_outer_height_same_filled_Newton_first_jet v S R (B*A)
    R1 SR (mul_nonneg B0 A0) vS vJ
  intro x X
  have U : 1≤‖x‖ := by linarith
  exact (src x X).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (H _ U) B0)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualGraph_outer_log_power_absorbs_sixth_radial_gain
#print axioms EMClassification.Tod4.actualGraph_outer_Newton_same_height_from_log_source