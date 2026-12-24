import TOD4_GRAPH_MEAN_ZERO_LAX_MILGRAM_R6
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Restrict the true Hilbert bilinear form to the closed range of
a finite-dimensional Galerkin lift. This abstract proof keeps the
inner-product range instances out of the physical chart elaborator. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function Tod4
noncomputable section

theorem finite_graph_restricted_weak_inverse
    {S H J : Type*} [AddCommGroup S] [Module ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    (lift : S→ₗ[ℝ] H) (d : H→L[ℝ] J) (A : J→L[ℝ] J)
    (P κ : ℝ) (P₀ : 0<P) (κ₀ : 0<κ)
    (hP : ∀ u : H,‖u‖≤P*‖d u‖) (hA : ∀ v : J,κ*‖v‖^2≤ inner ℝ (A v) v)
    (f : H→L[ℝ] ℝ) :
    ∃ s : S,∀ t : S,inner ℝ (A (d (lift s))) (d (lift t))=f (lift t) := by
  let R := lift.range
  let _ : FiniteDimensional ℝ R := LinearMap.finiteDimensional_range lift
  let _ : CompleteSpace R := FiniteDimensional.complete ℝ R
  let dr := d.comp R.subtypeL
  let fr := f.comp R.subtypeL
  have e (r : R) : ‖r‖≤P*‖dr r‖ := hP r.1
  obtain ⟨r,hr,_⟩ := stationaryGraph_meanZero_weak_inverse dr A P κ P₀ κ₀ e hA fr
  obtain ⟨s,hs⟩ := r.property
  refine ⟨s,fun t=>?_⟩
  let τ : R := ⟨lift t,⟨t,rfl⟩⟩
  have h := hr.1 τ
  change inner ℝ (A (d r.1)) (d (lift t))=f (lift t) at h
  rw [←hs] at h
  exact h

#print axioms finite_graph_restricted_weak_inverse
end
end EMClassification.Tod3.SpinWeak
