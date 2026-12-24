import C30RSeatSpin.OriginalPhysicalTheSameFiniteRegularCutoffHasItsExactTrueReflectionAndMeasuredSeamWithoutChoosingAnotherRadius

/-! Use the very same global finite cutoff already on the doubled
physical manifold. Its closed inward band is exactly the original
linear normal band of its actual chart, including the outer edge 2.
Outside those rooms the existing cutoff is 4; no new global cutoff or
different unbounded end clock is introduced. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Topology Tod4 SpinClifford
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {X Ω I : Type*} [TopologicalSpace X] [ChartedSpace SpaceModel X]

theorem the_original_finite_cutoff_reads_its_exact_smooth_writer_and_has_no_other_points_in_its_positive_closed_band
    {U : Set X} (D : ActualPhysicalSphericalSeamNormalCover X I U)
    (r : X→ℝ) (ι : Ω×ℝ→X)
    (same : ∀i x,x∈D.O i → D.t i x=r x)
    (land : ∀p t,t∈Icc (0:ℝ) 2 → ∃i,ι (p,t)∈D.O i)
    (read : ∀p t,t∈Icc (0:ℝ) 2 → r (ι (p,t))=t)
    (covers : ∀x∈U,r x≤2 → ∃p,ι (p,r x)=x) :
    (∀x∈U,D.signed x≤2 → D.signed x=r x) ∧
    (∀x∈U,D.signed x≤2 → ∃p,ι (p,D.signed x)=x) ∧
    ∀p t,t∈Icc (0:ℝ) 2 → D.signed (ι (p,t))=t := by
  let profile := actual_spin_signed_profile_is_smooth_equal_to_the_original_normal_and_strictly_has_its_true_sign
  have pick (x : X) (hx : x∈U) (late : D.signed x≤2) : ∃i,x∈D.O i := by
    by_contra none
    have out : D.signed x=4 := by
      simp [ActualPhysicalSphericalSeamNormalCover.signed,none,hx]
    rw [out] at late
    norm_num at late
  have canonical (x : X) (hx : x∈U) (late : D.signed x≤2) : D.signed x=r x := by
    obtain ⟨i,hi⟩ := pick x hx late
    have pos := (D.positive x).mpr hx
    have size : |D.signed x|≤2 := by rwa [abs_of_pos pos]
    have realSize : |D.t i x|≤2 := profile.2.2.2.2.2 _ ((D.read i x hi) ▸ size)
    exact (D.read i x hi).trans ((profile.2.1 _ realSize).trans (same i x hi))
  refine ⟨canonical,?_,?_⟩
  · intro x hx late
    rw [canonical x hx late]
    exact covers x hx ((canonical x hx late) ▸ late)
  · intro p t ht
    obtain ⟨i,hi⟩ := land p t ht
    have line : D.t i (ι (p,t))=t := (same i _ hi).trans (read p t ht)
    rw [D.read i _ hi,line,profile.2.1 _ (by rw [abs_of_nonneg ht.1]; exact ht.2)]

#print axioms the_original_finite_cutoff_reads_its_exact_smooth_writer_and_has_no_other_points_in_its_positive_closed_band
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
