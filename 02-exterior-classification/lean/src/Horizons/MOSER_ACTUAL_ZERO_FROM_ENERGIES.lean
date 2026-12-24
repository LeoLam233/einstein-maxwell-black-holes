import TOD6_HORIZON_MOSER_ACTUAL_POSITIVE_ASSEMBLY_R2
import TOD6_HORIZON_MOSER_POSITIVE_PHASE_OF_POINT_R2

open Set Filter Function MeasureTheory Metric
namespace EMClassification
noncomputable section

theorem horizon_moser_actual_zero_from_uniform_energies
    (v : SpaceModel → ℝ) {Cv : NNReal} (hv : LipschitzWith Cv v)
    {B h E C : ℝ} (hV : ∀ x, v x ∈ Icc 0 B) (h₀ : v 0 = 0)
    (hh : 0 < h) (hE : 0 ≤ E) (hC : 1 ≤ C/(h/2)^2)
    (hGrad : ∀ m > 0, ∀ τ > 0, let z := fun x => Real.log ((m+τ)/(v x+τ))
      (∫ x in horizonCenteredPhysicalCube h, ‖fderiv ℝ z x‖^2) ≤ E)
    (hStep : ∀ m > 0, ∀ τ > 0, ∀ j, let z := fun x => Real.log ((m+τ)/(v x+τ))
      let W := fun x => 1+max 0 (z x)
      let n := 3^j
      let s := horizonMoserRadius (h/2) (j+1)
      let t := horizonMoserRadius (h/2) j
      let p := horizonMoserP j
      (∫ x in closedBall (0:SpaceModel) s, W x^(6*n)) ^ (3*p)⁻¹ ≤
        (C*p^4/(t-s)^2)^p⁻¹*(∫ x in closedBall (0:SpaceModel) t, W x^(2*n)) ^ p⁻¹) :
    EqOn v 0 (ball (0 : SpaceModel) (h/4)) := by
  intro x hx
  change v x = 0
  apply le_antisymm _ (hV x).1
  by_contra! hPos
  have hX := ball_subset_ball (show h/4 ≤ h/2 by linarith) hx
  obtain ⟨m,hm,σ,hσ,Q,hFrac,hPhase⟩ :=
    horizon_moser_positive_phase_of_point_in_cube v hv.continuous hh hX hPos
  obtain ⟨a,ha,hPos⟩ := horizon_moser_actual_positive_from_cube_and_ball_moments
    v hv hV hh hm hσ hE hC hFrac hPhase (hGrad m hm) (hStep m hm)
  have hn := hPos 0 (mem_ball_self (by positivity))
  rw [h₀] at hn
  exact (not_lt_of_ge hn) ha

end
end EMClassification
#print axioms EMClassification.horizon_moser_actual_zero_from_uniform_energies
