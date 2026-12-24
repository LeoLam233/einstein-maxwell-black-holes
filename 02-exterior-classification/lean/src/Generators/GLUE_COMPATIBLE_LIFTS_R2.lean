import Mathlib.Topology.MetricSpace.Basic

open Set Function Filter
open scoped Topology
namespace EMClassification
noncomputable section

/-- Compatible local lifts assemble across the supremum of their
extension times. Only local equality of overlapping lifts is needed. -/
theorem horizon_generator_glue_compatible_lifts
    {Y M : Type*} [TopologicalSpace Y]
    (Ψ : Y → M) (γ : ℝ → M) (q₀ : Y) {a b : ℝ} (T : Set ℝ)
    (f : ℝ → ℝ → Y)
    (hcofinal : ∀ t ∈ Ico a b, ∃ r ∈ T, t < r)
    (hC : ∀ r ∈ T, ContinuousOn (f r) (Icc a r))
    (hMap : ∀ r ∈ T, ∀ t ∈ Icc a r, Ψ (f r t) = γ t)
    (hAgree : ∀ r ∈ T, ∀ s ∈ T, ∀ t ∈ Icc a (min r s), f r t = f s t) :
    ∃ F : ℝ → Y, ContinuousOn F (Ico a b) ∧
      (∀ t ∈ Ico a b, Ψ (F t) = γ t) ∧
      ∀ r ∈ T, ∀ t ∈ Ico a b ∩ Icc a r, F t = f r t := by
  classical
  let chooseR (t : ℝ) (ht : t ∈ Ico a b) := Classical.choose (hcofinal t ht)
  have hChoice (t : ℝ) (ht : t ∈ Ico a b) :
      chooseR t ht ∈ T ∧ t < chooseR t ht := Classical.choose_spec (hcofinal t ht)
  let F := fun t : ℝ => if h : t ∈ Ico a b then f (chooseR t h) t else q₀
  have hEq (r : ℝ) (hr : r ∈ T) (t : ℝ) (ht : t ∈ Ico a b ∩ Icc a r) :
      F t = f r t := by
    have h := hChoice t ht.1
    rw [show F t = f (chooseR t ht.1) t by simp only [F,dite_eq_left ht.1]]
    exact hAgree _ h.1 r hr t ⟨ht.2.1,le_min h.2.le ht.2.2⟩
  refine ⟨F,?_,?_,hEq⟩
  · intro t ht
    obtain ⟨r,hr,htr⟩ := hcofinal t ht
    have hN : Ico a b ∩ Icc a r ∈ 𝓝[Ico a b] t := by
      have hLt := (isOpen_Iio.mem_nhds htr : Iio r ∈ 𝓝 t)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hLt] with s hs hsr
      exact ⟨hs,hs.1,hsr.le⟩
    have hSub : 𝓝[Ico a b] t ≤ 𝓝[Icc a r] t := by
      exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset hN inter_subset_right))
    have hTf := ((hC r hr t ⟨ht.1,htr.le⟩).mono_left hSub)
    have hEF : f r =ᶠ[𝓝[Ico a b] t] F := by filter_upwards [hN] with s hs; exact (hEq r hr s hs).symm
    change Tendsto F (𝓝[Ico a b] t) (𝓝 (F t))
    rw [hEq r hr t ⟨ht,ht.1,htr.le⟩]
    exact hTf.congr' hEF
  · intro t ht
    obtain ⟨r,hr,htr⟩ := hcofinal t ht
    rw [hEq r hr t ⟨ht,ht.1,htr.le⟩]
    exact hMap r hr t ⟨ht.1,htr.le⟩

end
end EMClassification
#print axioms EMClassification.horizon_generator_glue_compatible_lifts