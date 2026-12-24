import integration_tod3.SpinActualTheFiniteOriginalSphericalCollarsProduceOneGloballySmoothSignedDefiningFunctionEqualToTheTrueNormalNearEveryReflectingFace

/-! The uniform true local regular normal clocks live on one
physical measured double. Their one already used smooth cutoff is
odd under that same copy and vanishes just on its fixed seam.
The old open-end logarithmic height is not replaced. -/
namespace EMClassification.Tod3.SpinEnd
open Set Function Filter Tod4 SpinClifford
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

private theorem the_original_finite_signed_normal_profile_is_odd (r : ℝ) :
    actualSpinDoubleSignedProfile (-r)= -actualSpinDoubleSignedProfile r := by
  unfold actualSpinDoubleSignedProfile
  simp only [neg_neg]
  ring

theorem the_same_actual_finite_regular_normal_cover_gives_one_smooth_odd_cutoff_equal_to_its_true_local_normals_and_zero_exactly_on_the_seam
    {X I : Type*} [TopologicalSpace X] [ChartedSpace SpaceModel X] [Fintype I]
    {U : Set X} (C : ActualPhysicalSphericalSeamNormalCover X I U)
    (ρ : X≃ₜ X) (inv : ∀x,ρ (ρ x)=x)
    (keep : ∀ i x,x∈C.O i→ρ x∈C.O i)
    (anti : ∀ i x,x∈C.O i→C.t i (ρ x)= -C.t i x)
    (outside : ∀x,(¬ ∃ i,x∈C.O i)→(ρ x∈U↔x∉U)) :
    let s := C.signed
    ContMDiff CutModel RModel ∞ s ∧ U={x|0<s x} ∧
      (∀x,s (ρ x)= -s x) ∧
      (∀x,s x=0↔(x∉U ∧ ρ x∉U)) ∧
      ∀ i x,x∈C.O i→|C.t i x|<2→s=ᶠ[𝓝 x] C.t i := by
  intro s
  have odd (x : X) : s (ρ x)= -s x := by
    classical
    by_cases hit : ∃ i,x∈C.O i
    · obtain ⟨i,hi⟩ := hit
      change C.signed (ρ x)= -C.signed x
      rw [C.read i _ (keep i x hi),C.read i x hi,anti i x hi,
        the_original_finite_signed_normal_profile_is_odd]
    · have hit' : ¬∃ i,ρ x∈C.O i := by
        rintro ⟨i,h⟩
        exact hit ⟨i,by simpa only [inv] using keep i (ρ x) h⟩
      have flip := outside x hit
      by_cases xU : x∈U
      · have rU : ρ x∉U := fun h=>flip.mp h xU
        change C.signed (ρ x)= -C.signed x
        simp [ActualPhysicalSphericalSeamNormalCover.signed,hit,hit',xU,rU]
      · have rU : ρ x∈U := flip.mpr xU
        change C.signed (ρ x)= -C.signed x
        simp [ActualPhysicalSphericalSeamNormalCover.signed,hit,hit',xU,rU]
  refine ⟨C.global.1,C.global.2.1.symm,odd,?_,C.global.2.2⟩
  intro x
  constructor
  · intro h
    have hr : s (ρ x)=0 := by rw [odd x,h,neg_zero]
    exact ⟨fun H=> (ne_of_gt ((C.positive x).mpr H)) h,
      fun H=>(ne_of_gt ((C.positive (ρ x)).mpr H)) hr⟩
  · rintro ⟨hx,hr⟩
    have hh : ¬0<s x := fun h=>hx ((C.positive x).mp h)
    have rr : ¬0<s (ρ x) := fun h=>hr ((C.positive (ρ x)).mp h)
    rw [odd x] at rr
    exact le_antisymm (le_of_not_gt hh) (by linarith only [le_of_not_gt rr])

#print axioms the_same_actual_finite_regular_normal_cover_gives_one_smooth_odd_cutoff_equal_to_its_true_local_normals_and_zero_exactly_on_the_seam
end
end EMClassification.Tod3.SpinEnd
