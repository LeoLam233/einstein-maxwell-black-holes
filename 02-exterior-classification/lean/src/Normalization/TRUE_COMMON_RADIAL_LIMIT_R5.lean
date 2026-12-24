import TOD2_NORM_ACTUAL_ANNULAR_COMPARISON_R4
import TOD2_NORM_RADIAL_LIMIT_R5

/-! The far-end limit is the same for all directions, with the
original r^-α rate. The finite endpoints are on the same actual
end; the limit is not a separately specified directional datum. -/
namespace EMClassification
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 5000000

theorem norm_true_radial_common_limit {E Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (V : E→Y) (e a b : E) (C A R α : ℝ) (hR : 0<R) (hα : 0<α) (hC : 0≤C)
    (he : ‖e‖=1) (ha : a≠0) (hb : b≠0) (ab : inner ℝ a b=0)
    (along : ∀ (u : E), ‖u‖ = 1 → ∀ (r s : ℝ), R ≤ r → r ≤ s → ‖V (r • u) - V (s • u)‖ ≤ A * r^(-α))
    (full : ∀ (p : E), R ≤ ‖p‖ → ContDiffAt ℝ 1 V p ∧ ‖fderiv ℝ V p‖ ≤ C * ‖p‖^(-1-α:ℝ)) :
    ∃L:Y,(∀u:E,‖u‖=1→Tendsto (fun r:ℝ=>V (r • u)) atTop (𝓝 L)) ∧
      ∀ (x : E), 2 * R ≤ ‖x‖ → ‖V x - L‖ ≤ A * ‖x‖^(-α) := by
  have S (u : E) (hu : ‖u‖=1) (r : ℝ) (hr : 2*R≤r) :
      ‖V (r • u)-V (r • e)‖≤(4*C*(2^(-1-α:ℝ))⁻¹)*r^(-α) := by
    have rp : 0<r := by linarith only [hR,hr]
    have n (w : E) (h : ‖w‖=1) : ‖r • w‖=r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp,h,mul_one]
    have p (z : E) (hz : r/2≤‖z‖) :
        ContDiffAt ℝ 1 V z ∧ ‖fderiv ℝ V z‖≤C*(r/2)^(-1-α:ℝ) := by
      have hRz : R≤‖z‖ := (by linarith only [hr] : R≤r/2).trans hz
      refine ⟨(full z hRz).1,(full z hRz).2.trans ?_⟩
      apply mul_le_mul_of_nonneg_left _ hC
      exact Real.rpow_le_rpow_of_nonpos (half_pos rp) hz (by linarith only [hα])
    have Q := norm_true_end_common_sphere_comparison V (r • u) (r • e) a b r
      (C*(r/2)^(-1-α:ℝ)) rp (mul_nonneg hC (Real.rpow_nonneg (half_pos rp).le _))
      (n u hu) (n e he) ha hb ab p
    refine Q.trans_eq ?_
    rw [Real.div_rpow rp.le (by norm_num),div_eq_mul_inv]
    have t : r*r^(-1-α:ℝ)=r^(-α) := by
      calc
        _ = r^(1:ℝ)*r^(-1-α:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [←Real.rpow_add rp];congr 1;ring
    calc
      _ = (4*C*(2^(-1-α:ℝ))⁻¹)*(r*r^(-1-α:ℝ)) := by ring
      _ = _ := by rw [t]
  obtain ⟨L,hL,_⟩ := norm_killing_radial_power_limit (fun r:ℝ=>V (r • e)) R α A hα (along e he)
  have same (u : E) (hu : ‖u‖=1) : Tendsto (fun r:ℝ=>V (r • u)) atTop (𝓝 L) := by
    have H : Tendsto (fun r:ℝ=>‖V (r • u)-V (r • e)‖) atTop (𝓝 0) := by
      have B : Tendsto (fun r:ℝ=>(4*C*(2^(-1-α:ℝ))⁻¹)*r^(-α)) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (_root_.tendsto_rpow_neg_atTop hα).const_mul (4*C*(2^(-1-α:ℝ))⁻¹)
      exact squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
        ((eventually_ge_atTop (2*R)).mono (fun r hr=>S u hu r hr)) B
    have Z : Tendsto (fun r:ℝ=>V (r • u)-V (r • e)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr H
    simpa only [sub_add_cancel,zero_add] using Z.add hL
  refine ⟨L,same,fun x hx=>?_⟩
  let r := ‖x‖
  let u := r⁻¹ • x
  have rp : 0<r := by linarith only [hR,hx]
  have N : ‖u‖=1 := by dsimp [u];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)];exact inv_mul_cancel₀ rp.ne'
  have W : r • u=x := by dsimp [u];rw [smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
  have Q : Tendsto (fun s:ℝ=>‖V (r • u)-V (s • u)‖) atTop (𝓝 ‖V (r • u)-L‖) :=
    (tendsto_const_nhds.sub (same u N)).norm
  change ‖V x-L‖≤A*r^(-α)
  rw [←W]
  exact le_of_tendsto Q ((eventually_ge_atTop r).mono (fun s hs=>along u N r s
    ((by linarith only [hR,hx] : R≤r)) hs))

end
end EMClassification
#print axioms EMClassification.norm_true_radial_common_limit

