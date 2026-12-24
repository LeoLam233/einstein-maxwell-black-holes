import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set
namespace EMClassification

/-- Scalar change along a piecewise smooth lift. The finitely many
    junctions do not incur any derivative or integrability assumption. -/
theorem horizon_piecewise_scalar_increment_le
    (K : Finset ℝ) (f df : ℝ → ℝ) (C : ℝ) {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ K → HasDerivAt f (df t) t ∧ df t ≤ C) :
    f b-f a ≤ C*(b-a) := by
  classical
  induction K using Finset.induction_on generalizing a b with
  | empty =>
      rcases lt_or_eq_of_le hab with hlt|rfl
      · obtain ⟨t,ht,hs⟩ := exists_hasDerivAt_eq_slope f df hlt hf
          (fun t ht => (hd t ht (Finset.notMem_empty t)).1)
        have h0 := mul_le_mul_of_nonneg_right
          (show df t ≤ C from (hd t ht (Finset.notMem_empty t)).2) (sub_nonneg.mpr hab)
        rwa [(eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hs] at h0
      · simp
  | insert q K hq ih =>
      by_cases h : q ∈ Ioo a b
      · have hF₁ : f q-f a ≤ C*(q-a) := ih h.1.le
          (hf.mono (Icc_subset_Icc_right h.2.le)) (fun t ht hK =>
            hd t ⟨ht.1,ht.2.trans h.2⟩
              (fun ht' => (Finset.mem_insert.mp ht').elim
                (fun he => ht.2.ne he) hK))
        have hF₂ : f b-f q ≤ C*(b-q) := ih h.2.le
          (hf.mono (Icc_subset_Icc_left h.1.le)) (fun t ht hK =>
            hd t ⟨h.1.trans ht.1,ht.2⟩
              (fun ht' => (Finset.mem_insert.mp ht').elim
                (fun he => ht.1.ne he.symm) hK))
        linarith only [hF₁,hF₂]
      · exact ih hab hf fun t ht hK => hd t ht fun ht' =>
          (Finset.mem_insert.mp ht').elim (fun he => h (he ▸ ht)) hK

end EMClassification
#print axioms EMClassification.horizon_piecewise_scalar_increment_le