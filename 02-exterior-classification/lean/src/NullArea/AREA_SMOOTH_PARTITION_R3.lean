import HORIZON_ACTUAL_SMOOTH_CUTOFF_R2
import Mathlib.Algebra.BigOperators.Ring.Finset

open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Smooth compact graph-box partition, built using complements of
the true local cutoff functions. The sum equals one wherever one
original cutoff equals one. -/
theorem nullArea_partition_from_bumps {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (b : ι → M → ℝ)
    (hb : ∀ j, ContMDiff STModel 𝓘(ℝ) ∞ (b j) ∧ HasCompactSupport (b j) ∧
      ∀ x, b j x ∈ Icc (0:ℝ) 1) :
    ∃ w : ι → M → ℝ,
      (∀ j ∈ s, ContMDiff STModel 𝓘(ℝ) ∞ (w j) ∧ HasCompactSupport (w j) ∧
        tsupport (w j) ⊆ tsupport (b j) ∧ ∀ x, 0 ≤ w j x) ∧
      ∀ x, (∑ j ∈ s, w j x) = 1 - ∏ j ∈ s, (1 - b j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0,?_ ,?_⟩
    · simp
    · simp
  | @insert i s hi ih =>
    obtain ⟨w,hw,hs⟩ := ih
    let W : ι → M → ℝ := fun j x => if j = i then b i x else (1 - b i x) * w j x
    have hWi : W i = b i := by funext x; simp [W]
    have hWj (j : ι) (hji : j ≠ i) : W j = fun x => (1-b i x) * w j x := by
      funext x
      simp only [W,ite_eq_right hji]
    refine ⟨W,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hWi]
        exact ⟨(hb j).1,(hb j).2.1,Subset.rfl,fun x => ((hb j).2.2 x).1⟩
      · have hji : j ≠ i := fun h => hi (h ▸ hj)
        have hj' := hw j hj
        have hMul : tsupport (W j) ⊆ tsupport (w j) := by
          apply closure_mono
          intro x hx hzero
          apply hx
          change w j x = 0 at hzero
          rw [hWj j hji]
          simp only [hzero,mul_zero]
        refine ⟨?_,hj'.2.1.of_isClosed_subset isClosed_closure hMul,hMul.trans hj'.2.2.1,?_⟩
        · rw [hWj j hji]
          exact (contMDiff_const.sub (hb i).1).mul hj'.1
        · intro x
          rw [hWj j hji]
          exact mul_nonneg (sub_nonneg.mpr ((hb i).2.2 x).2) (hj'.2.2.2 x)
    · intro x
      rw [Finset.sum_insert hi,Finset.prod_insert hi,hWi]
      have hSum : (∑ j ∈ s, W j x) = (1 - b i x) * ∑ j ∈ s, w j x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hWj j (fun h => hi (h ▸ hj))]
      rw [hSum,hs]
      ring

end
end EMClassification
#print axioms EMClassification.nullArea_partition_from_bumps
