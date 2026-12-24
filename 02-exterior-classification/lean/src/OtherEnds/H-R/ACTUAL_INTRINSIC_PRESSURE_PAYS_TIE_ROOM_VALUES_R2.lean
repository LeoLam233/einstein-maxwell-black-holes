import TOD6_OTHER_END_ACTUAL_PRESSURE_INDEPENDENT_INWARD_DIRECTION_R4
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- The known true common pressure pays both written room branches at
an actual tie, without assuming equality for those particular written
functions in advance. This is the physical no-jump step. -/
theorem other_end_actual_intrinsic_pressure_pays_two_room_values_at_tie
    {M : Type*} [TopologicalSpace M] (j : SpaceModel → M)
    (x e d : SpaceModel) (L : Filter M)
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (U : SpaceModel → SpaceModel)
    (hj : ContinuousAt j x) (P : ℝ)
    (hP : OtherEndWrittenInwardPressureAt j x e L I U P)
    (A : Set M) (f g : SpaceModel → ℝ) (hL : 𝓝[A] (j x) = L)
    (hSign : ∀ᶠ y in 𝓝 x, j y ∈ A ↔ (0 < f y ∧ 0 < g y))
    (hf0 : f x = 0) (hg0 : g x = 0) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hI₁ : 0 < fderiv ℝ f x d) (hI₂ : 0 < fderiv ℝ g x d) :
    otherEndWrittenInwardPairing I f U x = P ∧ otherEndWrittenInwardPairing I g U x = P := by
  obtain ⟨B,a,b,hB,hAB,ha0,hb0,ha,hb,hAe,hBe,hPA,hPB⟩ := hP
  have hEq := other_end_actual_same_label_reads_equivalent_signed_tests j x B A
    (fun y => 0 < a y ∧ 0 < b y) (fun y => 0 < f y ∧ 0 < g y)
    hj (hB.trans hL.symm) hAB hSign
  have hFirst := other_end_actual_same_sector_written_pressures_allow_coincident_cut_rays I U a b f g
    x e d ha hb hf hg ha0 hb0 hf0 hg0 hEq hAe hBe hI₁ hI₂ (hPA.symm.trans hPB)
  have hNext := other_end_actual_same_sector_written_pressures_allow_coincident_cut_rays I U a b g f
    x e d ha hb hg hf ha0 hb0 hg0 hf0 (hEq.mono fun _ h => h.trans and_comm) hAe hBe hI₂ hI₁
    (hPA.symm.trans hPB)
  exact ⟨hFirst.trans hPA.symm,hNext.trans hPA.symm⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_intrinsic_pressure_pays_two_room_values_at_tie
