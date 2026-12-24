import TOD6_OTHER_END_ACTUAL_INTRINSIC_WRITTEN_PRESSURE_CAP_ALL_RAYS_R4
open Set Filter Function
open scoped Topology BigOperators
namespace EMClassification
noncomputable section

theorem other_end_actual_written_pairing_negates_same_test_field
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (f : SpaceModel → ℝ)
    (U : SpaceModel → SpaceModel) (x : SpaceModel) :
    otherEndWrittenInwardPairing I f (fun y => -U y) x =
      -otherEndWrittenInwardPairing I f U x := by
  simp only [otherEndWrittenInwardPairing,map_neg,neg_div]

/-- The two signs use the same original label and same local room.
Nothing about the inward direction is changed by reversing the test. -/
theorem other_end_actual_intrinsic_pressure_negates_same_test_field
    {M : Type*} [TopologicalSpace M] (j : SpaceModel → M) (x e : SpaceModel)
    (L : Filter M) (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (U : SpaceModel → SpaceModel)
    (p : ℝ) (hP : OtherEndWrittenInwardPressureAt j x e L I U p) :
    OtherEndWrittenInwardPressureAt j x e L I (fun y => -U y) (-p) := by
  obtain ⟨A,f,g,hA,hS,hf0,hg0,hf,hg,hFe,hGe,hfP,hgP⟩ := hP
  refine ⟨A,f,g,hA,hS,hf0,hg0,hf,hg,hFe,hGe,?_,?_⟩
  · rw [other_end_actual_written_pairing_negates_same_test_field,hfP]
  · rw [other_end_actual_written_pairing_negates_same_test_field,hgP]

/-- The two uniform one-sided bounds yield convergence of the actual
signed physical pressure over the same arbitrary family of labels. -/
theorem other_end_actual_same_label_two_pressure_signs_vanish_cofinally
    {A : Type*} (r : A → ℝ) (p : A → ℝ)
    (hP : ∀ ε > 0, ∃ R, ∀ l, R < r l → p l < ε)
    (hN : ∀ ε > 0, ∃ R, ∀ l, R < r l → -p l < ε) :
    Tendsto p (comap r atTop) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R₁,hR₁⟩ := hP ε hε
  obtain ⟨R₂,hR₂⟩ := hN ε hε
  rw [Filter.eventually_comap]
  apply eventually_atTop.mpr
  refine ⟨max R₁ R₂+1,?_⟩
  intro b hb l hl
  have hr : max R₁ R₂ < r l := by rw [hl]; linarith
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨by linarith only [hR₂ l ((le_max_right R₁ R₂).trans_lt hr)],
    hR₁ l ((le_max_left R₁ R₂).trans_lt hr)⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_written_pairing_negates_same_test_field
#print axioms EMClassification.other_end_actual_intrinsic_pressure_negates_same_test_field
#print axioms EMClassification.other_end_actual_same_label_two_pressure_signs_vanish_cofinally
