import TOD2_NORM_ACTUAL_KID_UNIFORM_RAY_GROWTH_R2

/-! Turn the zero common L limit into a relative bound on the
entire actual DT and L, not just their derivative along one ray.
The initial radius of the finite absorption is reselected at x. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4190
set_option maxHeartbeats 2100000

theorem norm_KID_zero_common_skew_improves_actual_relative_rates
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (T : E→F) (L : E→G) (R₀ α C : ℝ) (ha : 0<α) (hC : 0≤C)
    (all : ∀x:E,R₀<‖x‖→
      (ContDiffAt ℝ 1 T x ∧ ContDiffAt ℝ 1 L x) ∧
      ‖fderiv ℝ T x‖≤C*‖L x‖+C*‖x‖^(-1-α:ℝ)*‖T x‖ ∧
      ‖fderiv ℝ L x‖≤C*‖x‖^(-2-α:ℝ)*‖T x‖+C*‖x‖^(-1-α:ℝ)*‖L x‖)
    (zero : ∀u:E,‖u‖=1→Tendsto (fun r:ℝ=>L (r • u)) atTop (𝓝 0)) :
    ∃R>R₀,0<R ∧ ∀x:E,R≤‖x‖→
      ‖L x‖≤(2*C/α)*‖x‖^(-1-α:ℝ)*‖T x‖ ∧
      ‖fderiv ℝ T x‖≤(2*C^2/α+C)*‖x‖^(-1-α:ℝ)*‖T x‖ := by
  obtain ⟨R,R₀R,hR,small⟩ := norm_KID_pick_absorption_radius α C R₀ ha
  refine ⟨R,R₀R,hR,?_⟩
  intro x hx
  let r := ‖x‖
  let u := r⁻¹ • x
  have rp : 0<r := hR.trans_le hx
  have unit : ‖u‖=1 := by
    dsimp [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)]
    exact inv_mul_cancel₀ rp.ne'
  have xu : r • u=x := by dsimp [u];rw [smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
  have small' : ((C^2+C)*(r^(-α)/α)+C*r^(-α))≤1/2 := by
    have mono := Real.rpow_le_rpow_of_nonpos hR hx (neg_nonpos.mpr ha.le)
    have a := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right mono ha.le)
      (add_nonneg (sq_nonneg C) hC)
    have b := mul_le_mul_of_nonneg_left mono hC
    exact (add_le_add a b).trans small
  have Read := norm_KID_actual_directed_ray_data T L R₀ r α C (R₀R.trans_le hx) rp all u unit
  have I := norm_killing_radial_first_endpoint_when_limit_zero
    (fun t:ℝ=>T (t • u)) (fun t:ℝ=>fderiv ℝ T (t • u) u)
    (fun t:ℝ=>L (t • u)) (fun t:ℝ=>fderiv ℝ L (t • u) u)
    α r C ha rp hC small' Read.1.1 Read.2.1.1 Read.1.2 Read.2.1.2
    (fun t ht=>(Read.2.2.1 t ht.le).1) (fun t ht=>(Read.2.2.1 t ht.le).2)
    (fun t ht=>(Read.2.2.2 t ht).1) (fun t ht=>(Read.2.2.2 t ht).2) (zero u unit)
  have G := I.2.1
  rw [xu] at G
  refine ⟨G,?_⟩
  exact ((all x (R₀R.trans_le hx)).2.1.trans
    (add_le_add (mul_le_mul_of_nonneg_left G hC) le_rfl)).trans_eq (by ring)

end
end EMClassification
#print axioms EMClassification.norm_KID_zero_common_skew_improves_actual_relative_rates

