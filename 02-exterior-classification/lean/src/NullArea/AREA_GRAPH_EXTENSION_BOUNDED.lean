import NULL_AREA_GRAPH_LOCAL_EXTENSION_R4

open Set Filter Function MeasureTheory
open scoped Topology
namespace EMClassification
noncomputable section

/-- Keep the global Rademacher height between the true lower and
upper faces. The clamp leaves all physical heights untouched. -/
theorem nullArea_graph_extension_bounded {U : Set SpaceModel}
    {b : U → ℝ} {K : NNReal} {l h : ℝ} (hl : l ≤ h)
    (hb : LipschitzWith K b) (hr : ∀ x, b x ∈ Icc l h) :
    ∃ B : SpaceModel → ℝ, LipschitzWith K B ∧ (∀ x, B x ∈ Icc l h) ∧
      (∀ x : U, B x.val = b x) ∧
      (∀ᵐ x : SpaceModel, DifferentiableAt ℝ B x) := by
  obtain ⟨H,hH,hEq,_,_⟩ := nullArea_graph_extension hb
  let C : ℝ → ℝ := fun s => min h (max l s)
  have hc : LipschitzWith 1 C := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul,Real.dist_eq]
    have mono : Monotone C := fun _ _ hxy =>
      min_le_min le_rfl (max_le_max le_rfl hxy)
    have leAdd (a b : ℝ) (hab : a ≤ b) : C b - C a ≤ b-a := by
      simp only [C]
      rcases le_total b l with hbl | hlb
      · rw [max_eq_left (hab.trans hbl),max_eq_left hbl]
        linarith
      · rw [max_eq_right hlb]
        rcases le_total a l with hal | hla
        · rw [max_eq_left hal,min_eq_right hl]
          have hm : min h b ≤ b := min_le_right _ _
          linarith
        · rw [max_eq_right hla]
          rcases le_total h a with hha | hah
          · rw [min_eq_left hha,min_eq_left (hha.trans hab)]
            linarith
          · rw [min_eq_right hah]
            have hm : min h b ≤ b := min_le_right _ _
            linarith
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr (mono hxy)),abs_of_nonpos (sub_nonpos.mpr hxy)]
      linarith only [leAdd x y hxy]
    · rw [abs_of_nonneg (sub_nonneg.mpr (mono hyx)),abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact leAdd y x hyx
  have hL : LipschitzWith K (C ∘ H) := by simpa only [one_mul] using hc.comp hH
  exact ⟨C ∘ H,hL,fun x => ⟨le_min hl (le_max_left _ _),min_le_left _ _⟩,
    fun x => by simp only [Function.comp_apply,hEq x,C,max_eq_right (hr x).1,
      min_eq_right (hr x).2], hL.ae_differentiableAt⟩

end
end EMClassification
#print axioms EMClassification.nullArea_graph_extension_bounded
