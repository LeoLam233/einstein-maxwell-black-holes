import TOD2_CORNER_GNC_ACTUAL_LOG_QUADRANT_ALL_WORDS_R11

namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_log_quadrant_numerator_is_flat_and_same_period
    (O:Set SpaceTimeModel) (o:IsOpen O) (κ:ℝ) (p q:ℕ) (i:Ix4)
    (h:SpaceTimeModel→ℝ) (H:ContDiffOn ℝ ∞ h O)
    (F:∀n:ℕ,gncRealSheetVanishBelow O h n)
    (P:ℝ) (Sh:∀x∈O,x+P • eAxis 0∈O) (Per:∀x∈O,h (x+P • eAxis 0)=h x) :
    let f:=gncActualLogQuadrantNumerator κ p q i h
    (∀n:ℕ,gncRealSheetVanishBelow O f n)∧∀x∈O,f (x+P • eAxis 0)=f x := by
  intro f
  have D (j:Ix4) := gnc_actual_ordinary_word_smoothOn_and_all_orders_flat O o h H F [j]
  have PT (j:Ix4) (x:SpaceTimeModel) (X:x∈O) :
      chartPartial h (x+P • eAxis 0) j=chartPartial h x j :=
    gnc_actual_periodic_physical_partial_same_translation h O o H P Per x X (Sh x X) j
  have R : ContDiffOn ℝ ∞ (axisRead 1) O := (axisRead 1).contDiff.contDiffOn
  have RE (x:SpaceTimeModel) : axisRead 1 (x+P • eAxis 0)=axisRead 1 x := by
    rw [map_add,map_smul,show axisRead 1 (eAxis 0)=0 by rfl,smul_zero,add_zero]
  have mulC (c:ℝ) (u:SpaceTimeModel→ℝ) (C:ContDiffOn ℝ ∞ u O)
      (U:∀k:ℕ,gncRealSheetVanishBelow O u k) (k:ℕ) :
      gncRealSheetVanishBelow O (fun x=>c*u x) k :=
    gnc_actual_real_sheet_left_smooth_multiplier_filtration _ _ O o k contDiffOn_const C (U k)
  let R₁ := fun x=>axisRead 1 x*chartPartial h x 1
  have RS : ContDiffOn ℝ ∞ R₁ O := R.mul (D 1).1
  have RF (k:ℕ) : gncRealSheetVanishBelow O R₁ k :=
    gnc_actual_real_sheet_left_smooth_multiplier_filtration _ _ O o k R (D 1).1 ((D 1).2 k)
  by_cases I:i=0
  · subst i
    refine ⟨fun n=>?_,fun x X=>?_⟩
    · let A:=fun x=>κ⁻¹*chartPartial h x 0+R₁ x
      have AS : ContDiffOn ℝ ∞ A O := (contDiffOn_const.mul (D 0).1).add RS
      have AF : gncRealSheetVanishBelow O A n :=
        gnc_actual_real_sheet_add_filtration _ _ O o (contDiffOn_const.mul (D 0).1) RS n
          (mulC _ _ (D 0).1 (D 0).2 n) (RF n)
      let B:=fun x=>(-(p:ℝ))*h x
      have BF := gnc_actual_real_sheet_add_filtration A B O o AS (contDiffOn_const.mul H) n AF
        (mulC _ h H F n)
      have E : f=(fun x=>A x+B x) := by
        funext x
        unfold f gncActualLogQuadrantNumerator
        rw [ite_eq_left (show (0:Ix4)=0 from rfl)]
        dsimp only [A,B,R₁]
        ring
      exact E.symm ▸ BF
    · unfold f gncActualLogQuadrantNumerator
      simp only [PT 0 x X,PT 1 x X,RE,Per x X]
  · by_cases J:i=1
    · subst i
      refine ⟨fun n=>?_,fun x X=>?_⟩
      · let B:=fun x=>(-(q:ℝ))*h x
        have BF := gnc_actual_real_sheet_add_filtration R₁ B O o RS (contDiffOn_const.mul H) n
          (RF n) (mulC _ h H F n)
        have E : f=(fun x=>R₁ x+B x) := by
          funext x
          unfold f gncActualLogQuadrantNumerator
          rw [ite_eq_right I,ite_eq_left (show (1:Ix4)=1 from rfl)]
          dsimp only [R₁,B]
          ring
        exact E.symm ▸ BF
      · unfold f gncActualLogQuadrantNumerator
        simp only [ite_eq_right I,PT 1 x X,RE,Per x X]
    · have E : f=(fun x=>chartPartial h x i) := by
        funext x
        unfold f gncActualLogQuadrantNumerator
        rw [ite_eq_right I,ite_eq_right J]
      rw [E]
      exact ⟨(D i).2,PT i⟩

theorem gnc_actual_log_quadrant_all_numerators_are_periodic_flat
    (O:Set SpaceTimeModel) (o:IsOpen O) (κ:ℝ) (h:SpaceTimeModel→ℝ)
    (H:ContDiffOn ℝ ∞ h O) (F:∀n:ℕ,gncRealSheetVanishBelow O h n)
    (P:ℝ) (Sh:∀x∈O,x+P • eAxis 0∈O) (Per:∀x∈O,h (x+P • eAxis 0)=h x)
    (I:List Ix4) :
    let f:=gncActualLogQuadrantWordNumerator κ I h
    ContDiffOn ℝ ∞ f O ∧ (∀n:ℕ,gncRealSheetVanishBelow O f n) ∧
      ∀x∈O,f (x+P • eAxis 0)=f x := by
  induction I with
  | nil => exact ⟨H,F,Per⟩
  | cons i I ih =>
      refine ⟨gnc_actual_log_quadrant_numerator_is_smooth O o κ _ _ _ _ ih.1,?_⟩
      exact gnc_actual_log_quadrant_numerator_is_flat_and_same_period O o κ _ _ _ _ ih.1 ih.2.1 P Sh ih.2.2

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_log_quadrant_numerator_is_flat_and_same_period
#print axioms EMClassification.WedgeEdge.gnc_actual_log_quadrant_all_numerators_are_periodic_flat
