import GEODESIC_ACTUAL_CORNER_COVECTORS
open Set Filter Function
open scoped Topology
namespace EMClassification

/-- Positivity of the same physical time covector at a null meeting
point yields actual short straddling intervals in the left and right
written legs. It also preserves any existing open chart conditions. -/
theorem other_end_actual_positive_time_jet_produces_two_straddling_parameters
    (f g : ℝ → ℝ) (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hF : HasDerivAt f u 1) (hG : HasDerivAt g v 0)
    (h0 : f 1 = 0) (h1 : g 0 = 0)
    (PL PR : ℝ → Prop)
    (hPL : ∀ᶠ t in 𝓝 (1:ℝ), PL t) (hPR : ∀ᶠ t in 𝓝 (0:ℝ), PR t) :
    ∃ l r : ℝ, 0 < l ∧ l < 1 ∧ 0 < r ∧ r < 1 ∧ f l < 0 ∧ 0 < g r ∧
      (∀ t ∈ Icc l 1, PL t) ∧ (∀ t ∈ Icc 0 r, PR t) := by
  have hf0 : HasDerivAt (fun t : ℝ => 1-t) (-1:ℝ) 0 := by
    exact (hasDerivAt_id (0:ℝ)).const_sub (1:ℝ)
  have hfd : HasDerivAt f u (1-(0:ℝ)) := by simpa using hF
  have hf : HasDerivAt (fun t : ℝ => f (1-t)) (-u) 0 := by
    have h := hfd.hasFDerivAt.comp_hasDerivAt 0 hf0
    change HasDerivAt (fun t : ℝ => f (1-t)) ((-1:ℝ) • u) 0 at h
    rwa [neg_one_smul] at h
  have hL := actual_negative_to_right hf (by simpa using h0) (neg_neg_of_pos hu)
  have hR := actual_negative_to_right hG.neg (by simp [h1]) (neg_neg_of_pos hv)
  obtain ⟨ε,hε,hEL⟩ := Metric.mem_nhds_iff.mp hPL
  obtain ⟨δ,hδ,hER⟩ := Metric.mem_nhds_iff.mp hPR
  have hlSmall : ∀ᶠ t in 𝓝[>] (0:ℝ), t < min ε 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hε zero_lt_one))
  have hrSmall : ∀ᶠ t in 𝓝[>] (0:ℝ), t < min δ 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ zero_lt_one))
  obtain ⟨s,⟨hs,hs'⟩,hspos⟩ := ((hL.and hlSmall).and self_mem_nhdsWithin).exists
  obtain ⟨t,⟨ht,ht'⟩,htpos⟩ := ((hR.and hrSmall).and self_mem_nhdsWithin).exists
  have hlε := (lt_min_iff.mp hs').1
  have hl1 := (lt_min_iff.mp hs').2
  have hrδ := (lt_min_iff.mp ht').1
  have hr1 := (lt_min_iff.mp ht').2
  have hs'pos : 0 < s := hspos
  have ht'pos : 0 < t := htpos
  refine ⟨1-s,t,sub_pos.mpr hl1,sub_lt_self _ hs'pos,ht'pos,hr1,hs,neg_neg_iff_pos.mp (show -g t < 0 from ht),?_,?_⟩
  · intro z hz
    apply hEL
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hz.2)]
    linarith [hz.1]
  · intro z hz
    apply hER
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hz.1]
    exact hz.2.trans_lt hrδ

end EMClassification
#print axioms EMClassification.other_end_actual_positive_time_jet_produces_two_straddling_parameters