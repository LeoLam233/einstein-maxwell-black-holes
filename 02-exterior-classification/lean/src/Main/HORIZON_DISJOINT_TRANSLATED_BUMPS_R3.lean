import HORIZON_RECURRENCE_OPEN_RETURNS_R3
import Mathlib.Topology.Algebra.Support

open Set Filter Function
open scoped Topology
namespace EMClassification

/-- A large time step and absence of late returns make any two
translated bumps disjoint on an actual neighborhood of each support
point. The conclusion is stronger than pointwise disjointness on Z. -/
theorem horizon_iterate_bumps_disjoint_near {X : Type*} [TopologicalSpace X]
    (G : X → X) (hG : Continuous G) {Z U : Set X} (hZ : MapsTo G Z Z)
    (f : X → ℝ) (hf : tsupport f ⊆ U)
    {N q : ℕ} (hq : N < q)
    (hno : ∀ n > N, ∀ z ∈ U ∩ Z, (G^[n]) z ∉ U)
    {x : X} (hx : x ∈ Z) {i j : ℕ} (hij : i ≠ j) :
    ∀ᶠ y in 𝓝 x, f ((G^[i*q]) y) * f ((G^[j*q]) y) = 0 := by
  have hs (i j : ℕ) (hij : i < j) :
      ¬ ((G^[i*q]) x ∈ tsupport f ∧ (G^[j*q]) x ∈ tsupport f) := by
    rintro ⟨hi,hj⟩
    have hz : (G^[i*q]) x ∈ Z := (hZ.iterate _ ) hx
    have hdist : q ≤ (j-i)*q := by
      simpa only [one_mul] using Nat.mul_le_mul_right q (show 1 ≤ j-i by omega)
    have hsum : (j-i)*q + i*q = j*q := by
      rw [← Nat.add_mul,Nat.sub_add_cancel hij.le]
    have hb := hno ((j-i)*q) (hq.trans_le hdist) ((G^[i*q]) x) ⟨hf hi,hz⟩
    rw [← Function.iterate_add_apply,hsum] at hb
    exact hb (hf hj)
  have hnot : ¬ ((G^[i*q]) x ∈ tsupport f ∧ (G^[j*q]) x ∈ tsupport f) := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact hs i j h
    · exact fun e => hs j i h e.symm
  by_cases hi : (G^[i*q]) x ∈ tsupport f
  · have hj : (G^[j*q]) x ∉ tsupport f := fun hj => hnot ⟨hi,hj⟩
    have hx' : (tsupport f)ᶜ ∈ 𝓝 ((G^[j*q]) x) := (show IsClosed (tsupport f) from isClosed_closure).isOpen_compl.mem_nhds hj
    filter_upwards [(hG.iterate (j*q)).continuousAt.eventually hx'] with y hy
    have he : f ((G^[j*q]) y) = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds
    rw [he,mul_zero]
  · have hx' : (tsupport f)ᶜ ∈ 𝓝 ((G^[i*q]) x) := (show IsClosed (tsupport f) from isClosed_closure).isOpen_compl.mem_nhds hi
    filter_upwards [(hG.iterate (i*q)).continuousAt.eventually hx'] with y hy
    have he : f ((G^[i*q]) y) = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds
    rw [he,zero_mul]

end EMClassification

#print axioms EMClassification.horizon_iterate_bumps_disjoint_near
