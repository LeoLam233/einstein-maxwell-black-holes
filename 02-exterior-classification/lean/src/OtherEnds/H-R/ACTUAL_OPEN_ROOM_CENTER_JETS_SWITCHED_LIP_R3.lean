import TOD6_OTHER_END_ACTUAL_TWO_SMOOTH_PAIRING_JETS_PAY_SWITCHED_SPEED_R2
open Set Filter Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- A common center margin for the two actual continued pairing jets pays
the same Lipschitz constant between arbitrary points of a smaller convex
projection room, including paths crossing the switching locus. -/
theorem other_end_actual_open_room_center_jets_switched_lip
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (L : ℝ) (phase f g F : E → ℝ)
    (hDf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hDg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hCf : ContinuousAt (fun y => ‖fderiv ℝ f y‖) x)
    (hCg : ContinuousAt (fun y => ‖fderiv ℝ g y‖) x)
    (hf : ‖fderiv ℝ f x‖ < L) (hg : ‖fderiv ℝ g x‖ < L)
    (hPhase : ∀ᶠ y in 𝓝 x, ContinuousAt phase y)
    (hCompat : ∀ᶠ y in 𝓝 x, phase y = 0 → f y = g y)
    (hRead : ∀ᶠ y in 𝓝 x, F y = if 0 ≤ phase y then f y else g y) :
    ∃ r > 0, ∀ a ∈ ball x r, ∀ b ∈ ball x r, dist (F a) (F b) ≤ L * dist a b := by
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp
    ((hDf.and (hCf (Iio_mem_nhds hf))).and
      ((hDg.and (hCg (Iio_mem_nhds hg))).and (hPhase.and (hCompat.and hRead))))
  refine ⟨r, hr, fun a ha b hb => ?_⟩
  let w : ℝ → E := fun t => a + t • (b - a)
  have hW (t : ℝ) : HasDerivAt w (b-a) t := by
    simpa only [w,id_eq,one_smul] using (((hasDerivAt_id t).smul_const (b-a)).const_add a)
  have hBall (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : w t ∈ ball x r := by
    have hEq : w t = (1-t) • a + t • b := by
      dsimp [w]; rw [smul_sub, sub_smul, one_smul]; abel
    rw [hEq]
    exact (convex_ball x r) ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hW0 : w 0 = a := by simp [w]
  have hW1 : w 1 = b := by simp [w]
  have hprice (k : E → ℝ)
      (hk : ∀ y ∈ ball x r, DifferentiableAt ℝ k y ∧ ‖fderiv ℝ k y‖ < L)
      (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ∃ v, HasDerivAt (fun u => k (w u)) v t ∧ |v| ≤ L * ‖b-a‖ := by
    obtain ⟨hD,hB⟩ := hk (w t) (hBall t ht)
    refine ⟨fderiv ℝ k (w t) (b-a), hD.hasFDerivAt.comp_hasDerivAt t (hW t), ?_⟩
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ k (w t)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hB.le (norm_nonneg _))
  have hStep := other_end_actual_two_smooth_pairing_jets_pay_switched_speed
    0 1 (L * ‖b-a‖) (phase ∘ w) (f ∘ w) (g ∘ w)
    (fun t ht => ((hR (hBall t ht)).2.2.1.comp (hW t).continuousAt).continuousWithinAt)
    (fun t ht => (hR (hBall t ht)).2.2.2.1)
    (hprice f (fun y hy => (hR hy).1))
    (hprice g (fun y hy => (hR hy).2.1))
    0 (by simp) 1 (by simp) zero_le_one
  simp only [Function.comp_apply,hW0,hW1,sub_zero,mul_one] at hStep
  rw [show dist a b = ‖b-a‖ from (dist_comm a b).trans (dist_eq_norm b a),
    Real.dist_eq,abs_sub_comm (F a) (F b),
    (hR ha).2.2.2.2,(hR hb).2.2.2.2]
  exact hStep
end
end EMClassification
#print axioms EMClassification.other_end_actual_open_room_center_jets_switched_lip
