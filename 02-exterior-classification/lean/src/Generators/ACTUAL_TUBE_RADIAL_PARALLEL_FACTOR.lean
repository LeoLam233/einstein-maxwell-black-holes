import TOD6_HORIZON_GENERATOR_ACTUAL_PULLED_NABLA_ZERO_WRITTEN
import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_LONGITUDINAL_FACTOR_WRITTEN

open Set Function
namespace EMClassification

/-- Convert radial covariance of the true longitudinal field to
    the fixed representative along the actual radial line. -/
theorem horizon_actual_tube_radial_parallel_factor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Cov2) (j K B : E → SpaceTimeModel) (x n : E) (κ : ℝ)
    (hB : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ B (x+t • n))
    (hZero : ∀ t ∈ Icc (0:ℝ) 1, normCutPullNabla G j B (x+t • n) n = 0) :
    let c := fun t : ℝ => (j (x+t • n),fderiv ℝ j (x+t • n) n)
    let L := fun t : ℝ => K (x+t • n)
    ContinuousOn (fun t => chartGamma G (c t).1 (c t).2) (Icc (0:ℝ) 1) →
    ParallelAlong G c L → B x = κ • K x →
    ∀ t ∈ Icc (0:ℝ) 1, B (x+t • n) = κ • K (x+t • n) := by
  dsimp only
  let y := fun t : ℝ => x+t • n
  let c := fun t : ℝ => (j (y t),fderiv ℝ j (y t) n)
  let L := fun t : ℝ => K (y t)
  let W := fun t : ℝ => B (y t)
  let dW := fun t : ℝ => fderiv ℝ B (y t) n
  intro hΓ hL h₀
  have hD (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt W (dW t) t := by
    have hy : HasDerivAt y n t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const n).const_add x
    exact (hB t ht).hasFDerivAt.comp_hasDerivAt t hy
  have hR (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      dW t + chartGamma G (c t).1 (c t).2 (W t) = 0 :=
    horizon_actual_pulled_nabla_zero_written G j B (x+t • n) n (hZero t ht)
  have hz : W 0 = κ • L 0 := by simpa only [W,L,y,zero_smul,add_zero] using h₀
  exact horizon_actual_radial_longitudinal_factor_of_written_derivative G c L W dW κ hΓ hL hD hR hz

end EMClassification
#print axioms EMClassification.horizon_actual_tube_radial_parallel_factor