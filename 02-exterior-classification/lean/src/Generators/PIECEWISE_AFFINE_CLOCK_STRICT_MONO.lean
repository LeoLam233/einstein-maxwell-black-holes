import TOD6_HORIZON_GENERATOR_PIECEWISE_SCALAR_INCREMENT

open Set
namespace EMClassification

theorem horizon_piecewise_affine_clock_strictly_mono
    (K : Finset ℝ) (f df : ℝ → ℝ) {a b : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ K → HasDerivAt f (df t) t ∧ 0 < df t) :
    f a < f b := by
  classical
  induction K using Finset.induction_on generalizing a b with
  | empty =>
      obtain ⟨t,ht,hs⟩ := exists_hasDerivAt_eq_slope f df hab hf
        (fun t ht => (hd t ht (Finset.notMem_empty t)).1)
      have hm := mul_pos (hd t ht (Finset.notMem_empty t)).2 (sub_pos.mpr hab)
      rw [(eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hs] at hm
      exact sub_pos.mp hm
  | insert q K hq ih =>
      by_cases h : q ∈ Ioo a b
      · have hL : f a < f q := ih h.1
          (hf.mono (Icc_subset_Icc_right h.2.le)) (fun t ht hK =>
            hd t ⟨ht.1,ht.2.trans h.2⟩
              (fun ht' => (Finset.mem_insert.mp ht').elim
                (fun he => ht.2.ne he) hK))
        have hR : f q < f b := ih h.2
          (hf.mono (Icc_subset_Icc_left h.1.le)) (fun t ht hK =>
            hd t ⟨h.1.trans ht.1,ht.2⟩
              (fun ht' => (Finset.mem_insert.mp ht').elim
                (fun he => ht.1.ne he.symm) hK))
        exact hL.trans hR
      · exact ih hab hf fun t ht hK => hd t ht fun ht' =>
          (Finset.mem_insert.mp ht').elim (fun he => h (he ▸ ht)) hK

end EMClassification
#print axioms EMClassification.horizon_piecewise_affine_clock_strictly_mono