import TOD6_HORIZON_GENERATOR_ACTUAL_AFFINE_SLICE_FIELD_FROM_GERMS
import TOD6_HORIZON_GENERATOR_ACTUAL_LOCAL_SLICE_SCREEN_ODE_CLOCK_R2

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification

noncomputable section
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- The restarted curve is genuinely in the exact old lifted slice,
    and solves the prescribed same chart-independent on-slice field. -/
theorem horizon_actual_affine_slice_ode_exists_in_same_slice
    (A : Set ((ℝ × B) × ℝ)) (e : B)
    (V : ((ℝ × B) × ℝ) → ((ℝ × B) × ℝ))
    (hV : ∀ p ∈ A, ∀ R : HorizonActualSliceHeightGerm A p,
      V p = horizonGraphHeightVector e R.h p)
    {p : (ℝ × B) × ℝ} (hp : p ∈ A) (R : HorizonActualSliceHeightGerm A p) :
    ∃ δ > (0:ℝ), ∃ f : ℝ → (ℝ × B) × ℝ, f p.1.1 = p ∧
      MapsTo f (Ioo (p.1.1-δ) (p.1.1+δ)) A ∧
      ∀ t ∈ Ioo (p.1.1-δ) (p.1.1+δ), HasDerivAt f (V (f t)) t := by
  have hpEq : p.2 = R.h p.1 := (R.read p.1 R.mem_U p.2 R.mem_J).mp hp
  have hh : ContDiffAt ℝ 2 R.h p.1 := R.hC.contDiffAt (R.open_U.mem_nhds R.mem_U)
  have hJ : R.h ⁻¹' R.J ∈ 𝓝 p.1 :=
    hh.continuousAt.preimage_mem_nhds (R.open_J.mem_nhds (hpEq ▸ R.mem_J))
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (inter_mem (R.open_U.mem_nhds R.mem_U) hJ)
  let t₀ := p.1.1
  let b₀ := p.1.2
  obtain ⟨β,hβ,δ,hδ,hβD⟩ :=
    horizon_actual_local_slice_screen_ode_with_clock R.h e b₀ t₀
      (hh.of_le (by norm_num : (1:WithTop ENat) ≤ 2))
      (ball p.1 ε) isOpen_ball (mem_ball_self hε)
  let z := fun t => (t,β t)
  let f := fun t => (z t,R.h (z t))
  have hz₀ : z t₀ = p.1 := Prod.ext rfl hβ
  have hf₀ : f t₀ = p := Prod.ext hz₀ ((congrArg R.h hz₀).trans hpEq.symm)
  let I : Set ℝ := Ioo (t₀-δ) (t₀+δ)
  have hF (t : ℝ) (ht : t ∈ I) : (f t).1 ∈ R.U ∧ (f t).2 ∈ R.J :=
    hBall (hβD t ht).1
  have hIn : MapsTo f I A := by
    intro t ht
    exact (R.read _ (hF t ht).1 _ (hF t ht).2).mpr rfl
  refine ⟨δ,hδ,f,hf₀,hIn,?_⟩
  intro t ht
  let R' : HorizonActualSliceHeightGerm A (f t) :=
    ⟨R.U,R.J,R.h,R.open_U,R.open_J,(hF t ht).1,(hF t ht).2,R.hC,R.read⟩
  have hdz : HasDerivAt z (horizonAffineScreenVelocity e (f t).2) t := by
    exact (hasDerivAt_id' t).prodMk (hβD t ht).2
  have hhd := (R.hC.contDiffAt (R.open_U.mem_nhds (hF t ht).1)).differentiableAt (by norm_num)
  rw [hV (f t) (hIn ht) R']
  exact hdz.prodMk (hhd.hasFDerivAt.comp_hasDerivAt t hdz)

end
end EMClassification
#print axioms EMClassification.horizon_actual_affine_slice_ode_exists_in_same_slice