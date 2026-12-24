import TOD6_OTHER_END_ACTUAL_ORIENTED_ARCLENGTH_CANNOT_CHANGE_CHART_CLOCK_R2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- A C¹ clock with unit squared derivative has a single local sign and
is affine there. The statement concerns a genuine open neighborhood of
the endpoint, so it can be used to identify germs before splicing. -/
theorem other_end_actual_a_smooth_unit_clock_is_locally_signed_translation
    (q : ℝ → ℝ) (t : ℝ) (hQ : ContDiffAt ℝ 1 q t)
    (hSq : ∀ᶠ s in 𝓝 t, (deriv q s)^2=1) :
    ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧ ∀ᶠ s in 𝓝 t, q s=q t+σ*(s-t) := by
  let σ := deriv q t
  have hσ₂ : σ^2=1 := hSq.self_of_nhds
  have hSign : σ=1 ∨ σ= -1 := by
    rcases mul_eq_zero.mp (show (σ-1)*(σ+1)=0 by nlinarith only [hσ₂]) with h|h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (by linarith only [h])
  have hCont : ContinuousAt (deriv q) t := (hQ.derivWithin (m:=0) (by decide)).continuousAt
  have hNear : ∀ᶠ s in 𝓝 t, deriv q s=σ := by
    rcases hSign with h|h
    · have hP : ∀ᶠ s in 𝓝 t, 0 < deriv q s := hCont (Ioi_mem_nhds (show 0<deriv q t by change 0<σ; rw [h]; norm_num))
      filter_upwards [hSq,hP] with s hs hp
      rw [h]
      nlinarith only [hs,hp]
    · have hM : ∀ᶠ s in 𝓝 t, deriv q s < 0 := hCont (Iio_mem_nhds (show deriv q t<0 by change σ<0; rw [h]; norm_num))
      filter_upwards [hSq,hM] with s hs hm
      rw [h]
      nlinarith only [hs,hm]
  have hEq : ∀ᶠ s in 𝓝 t, HasDerivAt q σ s := by
    filter_upwards [hQ.eventually (by decide),hNear] with s hs he
    exact he ▸ hs.differentiableAt_one.hasDerivAt
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hEq
  let a := t-ε/2
  let b := t+ε/2
  have ha : a<t := by dsimp [a]; linarith only [hε]
  have hb : t<b := by dsimp [b]; linarith only [hε]
  have hIn : Icc a b ⊆ ball t ε := by
    intro y hy
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    obtain ⟨h₁,h₂⟩ := hy
    dsimp [a,b] at h₁ h₂
    constructor <;> linarith only [h₁,h₂,hε]
  have hOn (y : ℝ) (hy : y ∈ Icc a b) : HasDerivAt q σ y := hBall (hIn hy)
  have hLaw := other_end_actual_oriented_arc_matches_same_arclength_clock id q a b σ (ha.trans hb)
    (fun y hy => (hOn y hy).continuousAt.continuousWithinAt)
    (fun y hy => hOn y ⟨hy.1.le,hy.2.le⟩)
  have ht' := hLaw t ⟨ha.le,hb.le⟩
  refine ⟨σ,hSign,?_⟩
  filter_upwards [Ioo_mem_nhds ha hb] with y hy
  have hy' := hLaw y ⟨hy.1.le,hy.2.le⟩
  change q t = q b+σ*(t-b) at ht'
  change q y = q b+σ*(y-b) at hy'
  linarith only [ht',hy']

end
end EMClassification
#print axioms EMClassification.other_end_actual_a_smooth_unit_clock_is_locally_signed_translation
