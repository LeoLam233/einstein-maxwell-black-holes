import NULL_AREA_FULL_FIBER_CAP_R3

open Set Filter Function MeasureTheory
namespace EMClassification
noncomputable section

/-- For each actual sphere label chart, the signed integral has the
physical area density as its outer measure factor, so the ordinary
fibre bound gives precisely that cell's original induced area. -/
theorem nullArea_weighted_label_fiber_cap {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {ρ : Y → ℝ} (hρ : Integrable ρ ν)
    (hPos : ∀ᵐ y ∂ν, 0 ≤ ρ y) {w : Y × ℝ → ℝ}
    (hI : Integrable (fun p => ρ p.1 * w p) (ν.prod volume))
    (hW : ∀ᵐ y ∂ν, (∫ s : ℝ, w (y,s)) ∈ Icc (0:ℝ) 1) :
    (∫ p, ρ p.1 * w p ∂ν.prod volume) ∈ Icc (0:ℝ) (∫ y, ρ y ∂ν) := by
  rw [integral_prod _ hI]
  have hL : ∀ᵐ y ∂ν, (∫ s : ℝ, ρ y * w (y,s)) ∈ Icc (0:ℝ) (ρ y) := by
    filter_upwards [hPos,hW] with y hy hz
    rw [integral_const_mul]
    exact ⟨mul_nonneg hy hz.1,by simpa using mul_le_mul_of_nonneg_left hz.2 hy⟩
  exact ⟨integral_nonneg_of_ae (hL.mono fun _ h => h.1),
    integral_mono_ae hI.integral_prod_left hρ (hL.mono fun _ h => h.2)⟩

end
end EMClassification
#print axioms EMClassification.nullArea_weighted_label_fiber_cap
