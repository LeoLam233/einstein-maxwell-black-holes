import TOD6_HORIZON_KERNEL_TAYLOR_ERROR_R3

open Set MeasureTheory Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

omit [MeasurableSpace E] in
theorem horizon_kernel_pointwise_taylor_radius
    {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E}
    (hL : HasFDerivAt f L x) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ δ > 0, ∀ r ∈ Ioo (0:ℝ) δ, ∀ z : E, ‖z‖ ≤ M →
      |f (x-r • z)-f x+r*L z| ≤ η*r*‖z‖ := by
  have hT := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hL).def hη
  obtain ⟨R,hR,hB⟩ := Metric.mem_nhds_iff.mp hT
  have hM' : 0 < M+1 := by linarith
  refine ⟨R/(M+1),div_pos hR hM',?_⟩
  intro r hr z hz
  have hrr := (lt_div_iff₀ hM').mp hr.2
  have hle : r*‖z‖ ≤ r*(M+1) := mul_le_mul_of_nonneg_left (by linarith) hr.1.le
  have hv : -r • z ∈ ball (0:E) R := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hr.1]
    exact hle.trans_lt hrr
  have h := hB hv
  change ‖f (x+(-r) • z)-f x-L ((-r) • z)‖ ≤ η*‖(-r) • z‖ at h
  simpa only [neg_smul,← sub_eq_add_neg,map_neg,map_smul,smul_eq_mul,sub_neg_eq_add,
    norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,mul_assoc] using h

/-- At every differentiability point of a Lipschitz test, the
kernel-differentiated mollification converges to that exact derivative.
Only the fixed kernel moments and same-point ordinary Taylor are used. -/
theorem horizon_kernel_derivative_limit
    (μ : Measure E) {f : E → ℝ} (D : E → ℝ) {L : E →L[ℝ] ℝ}
    {x v : E} (hL : HasFDerivAt f L x) {M : ℝ} (hM : 0 ≤ M)
    (hSupp : ∀ z, D z ≠ 0 → ‖z‖ ≤ M)
    (hD : Integrable D μ) (hLin : Integrable (fun z => L z*D z) μ)
    (hW : Integrable (fun z => ‖z‖*|D z|) μ)
    (hD₀ : (∫ z, D z ∂μ) = 0) (hMom : (∫ z, L z*D z ∂μ) = -L v)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (hF : ∀ n, Integrable (fun z => f (x-r n • z)*D z) μ) :
    Tendsto (fun n => (∫ z, f (x-r n • z)*D z ∂μ) / r n) atTop (𝓝 (L v)) := by
  let C := ∫ z, ‖z‖*|D z| ∂μ
  have hC : 0 ≤ C := integral_nonneg (fun z => mul_nonneg (norm_nonneg _) (abs_nonneg _))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε/(C+1)
  have hC' : 0 < C+1 := by linarith
  have hη : 0 < η := div_pos hε hC'
  have hSmall : η*C < ε := by
    dsimp [η]
    rw [div_mul_eq_mul_div,div_lt_iff₀ hC']
    nlinarith
  obtain ⟨δ,hδ,hT⟩ := horizon_kernel_pointwise_taylor_radius hL hM hη
  filter_upwards [hr₀.eventually (Iio_mem_nhds hδ)] with n hn
  rw [Real.dist_eq,horizon_kernel_taylor_identity μ f D L x v (hr n).ne' (hF n) hD hLin hD₀ hMom]
  let R := fun z => f (x-r n • z)-f x+r n*L z
  have hR : Integrable (fun z => R z*D z) μ := by
    convert ((hF n).sub (hD.const_mul (f x))).add (hLin.const_mul (r n)) using 1
    funext z
    dsimp [R]
    ring
  have hErr := horizon_kernel_taylor_error μ R D (hr n) hR hW
    (fun z hz => hT (r n) ⟨hr n,hn⟩ z (hSupp z hz))
  exact hErr.trans_lt hSmall

end
end EMClassification
#print axioms EMClassification.horizon_kernel_pointwise_taylor_radius
#print axioms EMClassification.horizon_kernel_derivative_limit
