import TOD4_TOD5_S1_ACTUAL_THE_SAME_SMOOTHED_CONORMAL_MARGIN_TRANSFERS_TO_EVERY_REAL_RECEIVING_CHART_WITH_ITS_OWN_INVERSE_NORM_R4
namespace EMClassification.Tod4
open Set Filter Function Topology Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 7200000 in
/-- Combine the same original sinh height on its inner cutoff
germ with the genuinely smooth annular interpolation. On the
overlap both conclusions concern the same written height in
the same physical metric; only the smaller of their margins
is spent. The statement tests the full open donor domain
used by the inward convolution, including donors crossing
the artificial cutoff transition. -/
theorem actualS1_same_native_cutoff_height_pays_one_full_ae_conormal_price_with_its_smaller_of_two_original_margins
    (V C A : Set SpaceModel) (VC : V⊆C∪A) (Co : IsOpen C) (Vo : IsOpen V)
    (w h : SpaceModel→ℝ)
    (g : ActualS1NativeProductModel→ActualS1NativeProductMetric)
    (m n : ℝ) (m₀ : 0<m) (n₀ : 0<n)
    (agree : EqOn w h C)
    (core : ∀ᵐ y ∂(volume : Measure SpaceModel).restrict C,
      ∀ v : ActualS1NativeProductModel,g (h y,y) v v≤0→g (h y,y) v (1,0)<0→
        m*‖v‖≤v.1-fderiv ℝ h y v.2)
    (ann : ∀ y∈A, ∀ v : ActualS1NativeProductModel,‖v‖=1→g (w y,y) v v≤0→
      g (w y,y) v (1,0)≤0→n≤v.1-fderiv ℝ w y v.2) :
    0<min m n∧∀ᵐ y ∂(volume : Measure SpaceModel).restrict V,
      ∀ v : ActualS1NativeProductModel,g (w y,y) v v≤0→g (w y,y) v (1,0)<0→
        min m n*‖v‖≤v.1-fderiv ℝ w y v.2 := by
  refine ⟨lt_min m₀ n₀,?_⟩
  have H := (ae_restrict_iff' Co.measurableSet).mp core
  have Vmem : ∀ᵐ y ∂(volume : Measure SpaceModel).restrict V,y∈C∪A := by
    exact (ae_restrict_mem Vo.measurableSet).mono (fun y Y=>VC Y)
  have M : (volume : Measure SpaceModel).restrict V≤volume := by
    simpa only [Measure.restrict_univ] using
      (Measure.restrict_mono (μ:=(volume : Measure SpaceModel)) (subset_univ V) le_rfl)
  filter_upwards [H.filter_mono (ae_mono M),Vmem] with y Y Z
  intro v s f
  rcases Z with X|X
  · have eq : w=ᶠ[𝓝 y] h := (Co.eventually_mem X).mono (fun y Y=>agree Y)
    have sq : g (h y,y) v v≤0 := (agree X) ▸ s
    have fw : g (h y,y) v (1,0)<0 := (agree X) ▸ f
    rw [eq.fderiv_eq]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg v)).trans (Y X v sq fw)
  · have positive :=
      actualS1_true_moved_conormal_margin_homogenizes_to_every_original_future_direction
        (g (w y,y)) (fderiv ℝ w y) n (ann y X) v s f
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg v)).trans positive

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_same_native_cutoff_height_pays_one_full_ae_conormal_price_with_its_smaller_of_two_original_margins
