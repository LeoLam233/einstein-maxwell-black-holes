import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Escape remains visible in one fixed planar projection when the
actual limiting normalized direction is not in its kernel. -/
theorem other_end_normalized_escape_projects_to_infinite_radius
    (P : E →L[ℝ] Y) (z : ℕ → E) (d : E)
    (hR : Tendsto (fun n => ‖z n‖) atTop atTop)
    (hD : Tendsto (fun n => ‖z n‖⁻¹ • z n) atTop (𝓝 d))
    (hd : P d ≠ 0) :
    Tendsto (fun n => ‖P (z n)‖) atTop atTop := by
  have hP := (P.continuous.continuousAt.tendsto.comp hD).norm
  have hp : 0 < ‖P d‖ := norm_pos_iff.mpr hd
  let c := ‖P d‖/2
  have hc : 0 < c := half_pos hp
  have hLower : ∀ᶠ n in atTop, c < ‖P (‖z n‖⁻¹ • z n)‖ :=
    hP.eventually (lt_mem_nhds (half_lt_self hp))
  apply tendsto_atTop.mpr
  intro b
  have hL := tendsto_atTop.mp hR ((max b 0+1)/c)
  filter_upwards [hL,hLower] with n hn hN
  have hr : 0 < ‖z n‖ :=
    (div_pos (add_pos_of_nonneg_of_pos (le_max_right b 0) zero_lt_one) hc).trans_le hn
  have hN' : c < ‖z n‖⁻¹ * ‖P (z n)‖ := by
    simpa only [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] using hN
  have hbR : max b 0+1 ≤ ‖z n‖*c := (div_le_iff₀ hc).mp hn
  have hpc : ‖z n‖*c < ‖P (z n)‖ := by
    have h := mul_lt_mul_of_pos_left hN' hr
    rwa [←mul_assoc,mul_inv_cancel₀ (ne_of_gt hr),one_mul] at h
  exact (le_max_left b 0).trans ((le_add_of_nonneg_right zero_le_one).trans (hbR.trans hpc.le))

end
end EMClassification
#print axioms EMClassification.other_end_normalized_escape_projects_to_infinite_radius
