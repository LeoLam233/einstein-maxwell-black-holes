import NULL_AREA_AC_TRUNCATED_R2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace EMClassification

/-- Smooth signed local Jacobians give absolute continuity of the true
null area across focal zeros on the entire compact truncated ray.
No differentiation of the square root at zero is involved. -/
theorem rayArea_ac_from_local_abs (A : ℝ → ℝ) (r : ℝ)
    (h : ∀ x ∈ uIcc 0 r, ∃ J : ℝ → ℝ, ContDiffAt ℝ 1 J x ∧
      A =ᶠ[𝓝[uIcc 0 r] x] (fun t => ‖J t‖)) :
    AbsolutelyContinuousOnInterval A 0 r := by
  have hlip : LocallyLipschitzOn (uIcc 0 r) A := by
    intro x hx
    obtain ⟨J,hJ,hEq⟩ := h x hx
    obtain ⟨K,U,hU,hLip⟩ := hJ.exists_lipschitzOnWith
    let T : Set ℝ := {t | A t = ‖J t‖} ∩ U
    have hT : T ∈ 𝓝[uIcc 0 r] x := inter_mem hEq (nhdsWithin_le_nhds hU)
    refine ⟨K,T,hT,?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [ha.1,hb.1]
    exact (dist_norm_norm_le _ _).trans (hLip.dist_le_mul a ha.2 b hb.2)
  obtain ⟨K,hK⟩ := hlip.exists_lipschitzOnWith_of_compact isCompact_uIcc
  exact hK.absolutelyContinuousOnInterval

theorem rayArea_local_abs_read {A G d b : ℝ → ℝ} {x : ℝ} {T : Set ℝ}
    (hG : ContDiffAt ℝ 1 G x) (hd : ContDiffAt ℝ 1 d x)
    (hb : ContDiffAt ℝ 1 b x) (hb₀ : b x ≠ 0)
    (h : ∀ᶠ t in 𝓝[T] x, 0 ≤ G t / b t ∧ A t = G t / b t * |d t|) :
    ∃ J : ℝ → ℝ, ContDiffAt ℝ 1 J x ∧ A =ᶠ[𝓝[T] x] (fun t => ‖J t‖) := by
  refine ⟨fun t => (G t / b t) * d t, (hG.div hb hb₀).mul hd,?_⟩
  filter_upwards [h] with t ht
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1]
  exact ht.2

end EMClassification
#print axioms EMClassification.rayArea_ac_from_local_abs
#print axioms EMClassification.rayArea_local_abs_read
