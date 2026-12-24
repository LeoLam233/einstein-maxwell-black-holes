import TOD6_OTHER_END_ACTUAL_ROOT_ROOM_PAYS_INTRINSIC_PRESSURE_COMPARISON_R4
open Set Filter Function Metric
open scoped Topology
namespace EMClassification
noncomputable section

/-- Continuity of the original pressure in a local frame is paid by
the exact center jets alone. The quantitative uniform cap, which fixes
a frame across distant labels, is not needed for this local fact. -/
theorem other_end_actual_root_pressure_continuous_from_exact_center_C1
    {M : Type*} [TopologicalSpace M]
    (j : SpaceModel → M) (A : Set M) (E : (LabelPlane × ℝ) ≃L[ℝ] SpaceModel)
    (x e : SpaceModel) (f g : SpaceModel → ℝ) (s t : LabelPlane → ℝ)
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (U : SpaceModel → SpaceModel) (P : LabelPlane → ℝ)
    (l h δ : ℝ) (hδ : 0 < δ)
    (hs0 : s 0 = 0) (ht0 : t 0 = 0) (hs : ContDiffAt ℝ 1 s 0) (ht : ContDiffAt ℝ 1 t 0)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (heF : 0 < fderiv ℝ f x e) (heG : 0 < fderiv ℝ g x e)
    (hSign : ∀ᶠ y in 𝓝 x, j y ∈ A ↔ 0 < f y ∧ 0 < g y)
    (hU : ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I f U) x)
    (hU' : ContDiffAt ℝ 1 (otherEndWrittenInwardPairing I g U) x)
    (hRoom : ∀ y ∈ ball 0 δ,
      let R := x+E (y,max (s y) (t y))
      s y ∈ Ioo l h ∧ t y ∈ Ioo l h ∧
      f (x+E (y,s y)) = 0 ∧ g (x+E (y,t y)) = 0 ∧
      StrictMonoOn (fun z => f (x+E (y,z))) (Ioo l h) ∧
      StrictMonoOn (fun z => g (x+E (y,z))) (Ioo l h) ∧ ContinuousAt j R ∧
      ∃ d, OtherEndWrittenInwardPressureAt j R d (𝓝[A] (j R)) I U (P y)) :
    ContinuousAt P 0 := by
  let B := max ‖fderiv ℝ s 0‖ ‖fderiv ℝ t 0‖
  let V := max ‖fderiv ℝ (otherEndWrittenInwardPairing I f U) x‖
    ‖fderiv ℝ (otherEndWrittenInwardPairing I g U) x‖
  let C := V*(‖E.toContinuousLinearMap‖*max 1 B)+1
  have hV : 0 ≤ V := (norm_nonneg _).trans (le_max_left _ _)
  have hC : V*(‖E.toContinuousLinearMap‖*max 1 B) < C := by dsimp [C]; linarith
  obtain ⟨r,hr,_,hL⟩ := other_end_actual_root_room_pays_intrinsic_pressure_comparison_from_its_center
    j A E x e f g s t I U P l h δ B V C hδ hV hC hs0 ht0 hs ht
    (le_max_left _ _) (le_max_right _ _) hf hg heF heG hSign hU hU'
    (fun w _ => by
      simpa only [Real.norm_eq_abs] using
        ((ContinuousLinearMap.le_opNorm (fderiv ℝ (otherEndWrittenInwardPairing I f U) x) w).trans
          (mul_le_mul_of_nonneg_right (show ‖fderiv ℝ (otherEndWrittenInwardPairing I f U) x‖ ≤ V
            from le_max_left _ _) (norm_nonneg w))))
    (fun w _ => by
      simpa only [Real.norm_eq_abs] using
        ((ContinuousLinearMap.le_opNorm (fderiv ℝ (otherEndWrittenInwardPairing I g U) x) w).trans
          (mul_le_mul_of_nonneg_right (show ‖fderiv ℝ (otherEndWrittenInwardPairing I g U) x‖ ≤ V
            from le_max_right _ _) (norm_nonneg w)))) hRoom
  have hLip : LipschitzOnWith ⟨C,by dsimp [C]; positivity⟩ P (ball 0 r) :=
    LipschitzOnWith.of_dist_le_mul (fun y hy z hz => hL y hy z hz)
  exact hLip.continuousOn.continuousAt (ball_mem_nhds _ hr)

end
end EMClassification
#print axioms EMClassification.other_end_actual_root_pressure_continuous_from_exact_center_C1
