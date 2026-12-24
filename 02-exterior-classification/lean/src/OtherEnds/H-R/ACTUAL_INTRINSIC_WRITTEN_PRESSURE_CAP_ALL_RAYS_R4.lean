import TOD6_OTHER_END_ACTUAL_SAME_SECTOR_PRESSURE_PARALLEL_ALLOWED_R3
import TOD6_OTHER_END_ACTUAL_SAME_LABEL_EQUIVALENT_SIGNED_TESTS
open Set Filter
open scoped Topology Matrix
namespace EMClassification
noncomputable section

/-- All actual written pressures at one labeled point where the same
projection direction is strictly inward. An ordinary room can repeat
its single constraint, while a corner may have coincident cut rays. -/
def OtherEndWrittenInwardPressureAt
    {M : Type*} [TopologicalSpace M]
    (j : SpaceModel → M) (x e : SpaceModel) (L : Filter M)
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (U : SpaceModel → SpaceModel) (p : ℝ) : Prop :=
  ∃ A : Set M, ∃ f g : SpaceModel → ℝ,
    𝓝[A] (j x) = L ∧ (∀ᶠ y in 𝓝 x, j y ∈ A ↔ (0 < f y ∧ 0 < g y)) ∧
    f x = 0 ∧ g x = 0 ∧ DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x ∧
    0 < fderiv ℝ f x e ∧ 0 < fderiv ℝ g x e ∧
    p = otherEndWrittenInwardPairing I f U x ∧ p = otherEndWrittenInwardPairing I g U x

theorem other_end_actual_one_written_pressure_in_real_cap_even_at_coincident_cut_rays
    {M : Type*} [TopologicalSpace M]
    (j : SpaceModel → M) (x e : SpaceModel) (L : Filter M)
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (U : SpaceModel → SpaceModel)
    (hj : ContinuousAt j x) (s t : ℝ)
    (hs : OtherEndWrittenInwardPressureAt j x e L I U s)
    (ht : OtherEndWrittenInwardPressureAt j x e L I U t) : s = t := by
  obtain ⟨A,f,g,hA,hS,h0F,h0G,hF,hG,hFe,hGe,hs,hs'⟩ := hs
  obtain ⟨B,a,b,hB,hT,h0A,h0B,hDA,hDB,hAe,hBe,ht,ht'⟩ := ht
  have hEq := other_end_actual_same_label_reads_equivalent_signed_tests j x A B
    (fun y => 0 < f y ∧ 0 < g y) (fun y => 0 < a y ∧ 0 < b y)
    hj (hA.trans hB.symm) hS hT
  have h := other_end_actual_same_sector_written_pressures_allow_coincident_cut_rays I U f g a b
    x e e hF hG hDA hDB h0F h0G h0A h0B hEq hFe hGe hAe hBe (hs.symm.trans hs')
  exact hs.trans (h.symm.trans ht.symm)

theorem other_end_actual_ordinary_one_written_pressure_is_valid_in_cap
    {M : Type*} [TopologicalSpace M] (j : SpaceModel → M) (x e : SpaceModel)
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (U : SpaceModel → SpaceModel)
    (A : Set M) (f : SpaceModel → ℝ) (hf0 : f x = 0) (hf : DifferentiableAt ℝ f x)
    (hIn : 0 < fderiv ℝ f x e)
    (hSign : ∀ᶠ y in 𝓝 x, j y ∈ A ↔ 0 < f y) :
    OtherEndWrittenInwardPressureAt j x e (𝓝[A] (j x)) I U
      (otherEndWrittenInwardPairing I f U x) := by
  exact ⟨A,f,f,rfl,hSign.mono (fun _ h => h.trans and_self_iff.symm),
    hf0,hf0,hf,hf,hIn,hIn,rfl,rfl⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_one_written_pressure_in_real_cap_even_at_coincident_cut_rays
#print axioms EMClassification.other_end_actual_ordinary_one_written_pressure_is_valid_in_cap
