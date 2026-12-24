import integration_tod3.SpinFiniteApproxCompact
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The nontrivial closed-manifold Poincaré inference in C30R.
The strong subsequence is in the true scalar L² image, obtained
from finite-dimensional approximants; the gradient closes in
the same graph. No L² estimate is used in that step. -/
namespace EMClassification.Tod4
open Set Filter Function Tod3.SpinCompactness
open scoped Topology
noncomputable section

variable {H L G : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem stationaryGraph_meanZero_Poincare_of_closed_graph
    (load : H →L[ℝ] L) (grad : H →L[ℝ] G)
    (hNorm : ∀ u, ‖u‖^2=‖load u‖^2+‖grad u‖^2)
    (hGraph : IsClosed (range (fun u : H => (load u,grad u))))
    (hMeanZero : ∀ u,grad u=0 → u=0)
    (hApprox : ∀ δ>0, ∃ K : Submodule ℝ L, ∃ _ : FiniteDimensional ℝ K,
      ∀ u : H, ‖u‖≤1 → ∃ v : K, ‖load u-(v:L)‖≤δ) :
    ∃ C>0,∀ u, ‖u‖≤C*‖grad u‖ := by
  by_contra! h
  let r : ℕ → ℝ := fun n => ((1:ℝ)/2)^n
  have hr (n : ℕ) : 0 < r n := pow_pos (by norm_num) _
  have hBad (n : ℕ) : ∃ u : H,(r n)⁻¹*‖grad u‖<‖u‖ := h _ (inv_pos.mpr (hr n))
  choose u hu using hBad
  have hup (n : ℕ) : 0 < ‖u n‖ :=
    (mul_nonneg (inv_nonneg.mpr (hr n).le) (norm_nonneg _)).trans_lt (hu n)
  let w : ℕ → H := fun n => ‖u n‖⁻¹ • u n
  have hw (n : ℕ) : ‖w n‖=1 := by
    change ‖‖u n‖⁻¹ • u n‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hup n)),inv_mul_cancel₀ (hup n).ne']
  have hd (n : ℕ) : ‖grad (w n)‖≤r n := by
    change ‖grad (‖u n‖⁻¹ • u n)‖≤r n
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hup n)),←div_eq_inv_mul]
    apply (div_le_iff₀ (hup n)).mpr
    exact (by
      have hn := hu n
      rw [←div_eq_inv_mul] at hn
      have z := (div_lt_iff₀ (hr n)).mp hn
      simpa only [mul_comm] using z.le)
  have hV (n : ℕ) : ‖load (w n)‖≤1 := by
    have he := hNorm (w n)
    rw [hw] at he
    nlinarith only [sq_nonneg ‖grad (w n)‖,norm_nonneg (load (w n)),he]
  obtain ⟨z,j,hj,hz⟩ := strong_subsequence_of_finite_approximants
    (q:=load ∘ w) (M:=1) hV (fun δ hδ => by
      obtain ⟨K,Q,hK⟩ := hApprox δ hδ
      exact ⟨K,Q,fun n => hK (w n) (hw n).le⟩)
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hd0 : Tendsto (fun n => ‖grad (w (j n))‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (Eventually.of_forall (fun n => hd (j n))) (hr0.comp hj.tendsto_atTop)
  have hGradient : Tendsto (fun n => grad (w (j n))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hd0
  have hLimit : Tendsto (fun n => (load (w (j n)),grad (w (j n)))) atTop (𝓝 (z,0)) :=
    hz.prodMk_nhds hGradient
  obtain ⟨v,hv⟩ := hGraph.mem_of_tendsto hLimit (Eventually.of_forall (fun n =>
    mem_range_self (w (j n))))
  have h0 : v=0 := hMeanZero v (congrArg Prod.snd hv)
  have hz0 : z=0 := by simpa only [h0,map_zero] using (congrArg Prod.fst hv).symm
  have hSum : Tendsto (fun n => ‖load (w (j n))‖^2+‖grad (w (j n))‖^2) atTop (𝓝 (0:ℝ)) := by
    rw [hz0] at hz
    simpa only [Function.comp_apply,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add] using
      ((hz.norm.pow 2).add (hGradient.norm.pow 2))
  have hConst : (fun n => ‖load (w (j n))‖^2+‖grad (w (j n))‖^2) = fun _ => (1:ℝ) := by
    funext n
    rw [←hNorm,hw,one_pow]
  rw [hConst] at hSum
  exact zero_ne_one (tendsto_nhds_unique hSum tendsto_const_nhds)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.stationaryGraph_meanZero_Poincare_of_closed_graph