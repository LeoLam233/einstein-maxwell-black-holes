import NULL_AREA_ACTUAL_STATIONARY_WAVE
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem horizon_tendsto_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {f : ℕ → X →L[ℝ] Y} {f₀ : X →L[ℝ] Y} {u : ℕ → X} {u₀ : X}
      (hf : Tendsto f atTop (𝓝 f₀)) (hu : Tendsto u atTop (𝓝 u₀)) :
      Tendsto (fun n => f n (u n)) atTop (𝓝 (f₀ u₀)) := by
  have h : Continuous (fun z : (X →L[ℝ] Y) × X => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact h.continuousAt.tendsto.comp (hf.prodMk_nhds hu)

/-- A converging sequence of written return differentials is still
a true Lorentz isometry at the source/target limit, even though the
target coordinate metric varies with each returning base point. -/
theorem horizon_limit_isometry_of_tendsto
    (A : ℕ → E →L[ℝ] E) (A₀ : E →L[ℝ] E)
    (G : ℕ → E →L[ℝ] E →L[ℝ] ℝ) (G₀ B : E →L[ℝ] E →L[ℝ] ℝ)
    (hA : Tendsto A atTop (𝓝 A₀)) (hG : Tendsto G atTop (𝓝 G₀))
    (hIso : ∀ n x y, G n (A n x) (A n y) = B x y) :
    ∀ x y, G₀ (A₀ x) (A₀ y) = B x y := by
  intro x y
  have hx := horizon_tendsto_apply (X:=E) (Y:=E) hA (show Tendsto (fun _ : ℕ => x) atTop (𝓝 x) from tendsto_const_nhds)
  have hy := horizon_tendsto_apply (X:=E) (Y:=E) hA (show Tendsto (fun _ : ℕ => y) atTop (𝓝 y) from tendsto_const_nhds)
  have h := horizon_tendsto_apply (X:=E) (Y:=ℝ) (horizon_tendsto_apply (X:=E) (Y:=E →L[ℝ] ℝ) hG hx) hy
  have funEq : (fun n => G n (A n x) (A n y)) = fun _ => B x y := funext fun n => hIso n x y
  rw [funEq] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- The true Lorentz limit of returning differentials is invertible
by nondegeneracy of the original source metric and equal dimension. -/
theorem horizon_limit_isometry_invertible [FiniteDimensional ℝ E]
    (B G : E →L[ℝ] E →L[ℝ] ℝ) (A : E →L[ℝ] E)
    (hIso : ∀ x y, G (A x) (A y) = B x y)
    (hND : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∃ L : E ≃L[ℝ] E, L.toContinuousLinearMap = A := by
  have hin : Injective A := by
    intro x y hxy
    have h0 : A (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    have he (z : E) : B (x-y) z = 0 := by
      rw [← hIso,h0,map_zero,zero_apply]
    exact sub_eq_zero.mp (hND _ he)
  have hsur : Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=A.toLinearMap) rfl).mp hin
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hin,hsur⟩).toContinuousLinearEquiv,rfl⟩

end
end EMClassification
#print axioms EMClassification.horizon_limit_isometry_of_tendsto
#print axioms EMClassification.horizon_limit_isometry_invertible
