import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff Interval
namespace EMClassification
noncomputable section

/-- A speed smooth at the restart point really has a smooth primitive
with that speed on a full neighborhood. No global regularity of the native
speed is assumed; clamp to a smaller interval only to form the integral. -/
theorem other_end_actual_native_speed_has_own_local_smooth_primitive
    (m : ℝ → ℝ) (t : ℝ) (hm : ContDiffAt ℝ ∞ m t) :
    ∃ F : ℝ → ℝ, F t=0 ∧ ContDiffAt ℝ ∞ F t ∧
      ∀ᶠ u in 𝓝 t, HasDerivAt F (m u) u := by
  have hm₁ : ContDiffAt ℝ 1 m t := hm.of_le (by simp)
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (hm₁.eventually (by decide))
  let J (u : ℝ) := max (t-δ/2) (min (t+δ/2) u)
  have hJ : Continuous J := continuous_const.max (continuous_const.min continuous_id)
  have hRange (u : ℝ) : J u ∈ ball t δ := by
    have hLo : t-δ/2 ≤ J u := le_max_left _ _
    have hHi : J u ≤ t+δ/2 := max_le (by linarith only [hδ]) (min_le_left _ _)
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [hδ,hLo,hHi]
  have hEq : J =ᶠ[𝓝 t] id := by
    filter_upwards [ball_mem_nhds t (half_pos hδ)] with u hu
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hu
    change max (t-δ/2) (min (t+δ/2) u) = u
    rw [min_eq_right (by linarith only [hu.2]),max_eq_right (by linarith only [hu.1])]
  let m' := m ∘ J
  have hC : Continuous m' := continuous_iff_continuousAt.mpr
    (fun u => ((show ContDiffAt ℝ 1 m (J u) from hBall (hRange u)).continuousAt).comp hJ.continuousAt)
  have hE : m' =ᶠ[𝓝 t] m := hEq.mono (fun u hu => congrArg m hu)
  have hS : ContDiffAt ℝ ∞ m' t := hm.congr_of_eventuallyEq hE
  let F (u : ℝ) := ∫ z in t..u, m' z
  have hD (u : ℝ) : HasDerivAt F (m' u) u :=
    intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable _ _)
      (hC.continuousOn.stronglyMeasurableAtFilter (μ:=volume) isOpen_univ u (by simp)) hC.continuousAt
  have hFCont : Continuous F := continuous_iff_continuousAt.mpr (fun u => (hD u).continuousAt)
  have hFC : ContDiffAt ℝ ∞ F t := by
    rw [contDiffAt_infty]
    intro n
    cases n with
    | zero => exact (contDiff_zero.mpr hFCont).contDiffAt
    | succ k =>
      apply contDiffAt_succ_iff_hasFDerivAt.mpr
      let G (u : ℝ) := (m' u) • (ContinuousLinearMap.id ℝ ℝ)
      refine ⟨G,⟨univ,univ_mem,?_⟩,?_⟩
      · intro u _
        have hMap : G u = ContinuousLinearMap.toSpanSingleton ℝ (m' u) := by
          apply DFunLike.ext
          intro a
          change m' u*a = a*m' u
          exact mul_comm _ _
        rw [hMap]
        exact (hD u).hasFDerivAt
      · have hmK : ContDiffAt ℝ (k:WithTop ENat) m' t := hS.of_le (by simp)
        exact (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ ℝ)).contDiff.contDiffAt.comp t hmK
  refine ⟨F,by simp [F],hFC,?_⟩
  exact hE.mono (fun u hu => hu ▸ hD u)

end
end EMClassification
#print axioms EMClassification.other_end_actual_native_speed_has_own_local_smooth_primitive
