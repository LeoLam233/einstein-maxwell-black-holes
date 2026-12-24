import GEODESIC_ACTUAL_JOINT_FIRST_R2

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

theorem joint_compact {P : ℝ → ℝ → Prop}
    (hP : ∀ t ∈ Icc (0:ℝ) 1, ∀ᶠ p in jointFilter t, P p.1 p.2) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, P e t := by
  choose A hA U hU hsub using fun t ht => Filter.mem_prod_iff.mp (hP t ht)
  obtain ⟨T,hT⟩ := isCompact_Icc.elim_nhdsWithin_subcover' U hU
  have ha : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i : T, e ∈ A i.val.val i.val.property :=
    eventually_all.mpr (fun i => hA i.val.val i.val.property)
  filter_upwards [ha] with e he t ht
  obtain ⟨u,hu⟩ := Set.mem_iUnion.mp (hT ht)
  obtain ⟨hU',htu⟩ := Set.mem_iUnion.mp hu
  exact hsub u u.property (show (e,t) ∈ A u u.property ×ˢ U u u.property from ⟨he ⟨u,hU'⟩,htu⟩)

theorem joint_self {t : ℝ} :
    ∀ᶠ p in jointFilter t, (0:ℝ) < p.1 ∧ p.2 ∈ Icc (0:ℝ) 1 := by
  exact Filter.mem_prod_iff.mpr ⟨Ioi (0:ℝ),self_mem_nhdsWithin,Icc (0:ℝ) 1,
    self_mem_nhdsWithin,fun _ h => h⟩

theorem JointFirst.neg {f : ℝ → ℝ → ℝ} {t v : ℝ}
    (h : JointFirst f t v) (hv : v < 0) (hz : ∀ s ∈ Icc (0:ℝ) 1, f 0 s = 0) :
    ∀ᶠ p in jointFilter t, f p.1 p.2 < 0 := by
  filter_upwards [joint_self,h.secant.eventually (gt_mem_nhds hv)] with p hp h'
  change p.1⁻¹ • (f p.1 p.2 - f 0 p.2) < 0 at h'
  rw [smul_eq_mul,hz _ hp.2,sub_zero] at h'
  exact neg_of_mul_neg_right h' (inv_nonneg.mpr hp.1.le)

theorem eventually_segment {P : ℝ → Prop} (h : ∀ᶠ e in 𝓝[>] (0:ℝ), P e) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ ∀ r ∈ Ioc (0:ℝ) e, P r := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhdsWithin_iff.mp h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hδ)] with e he h'
  refine ⟨he,fun r hr => hh ⟨?_,hr.1⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr.1]
  exact hr.2.trans_lt h'

theorem decrease_on_segment {f : ℝ → ℝ} {e : ℝ} (he : 0 < e)
    (hc : ContinuousAt f 0) (h : ∀ r ∈ Ioc (0:ℝ) e, ∃ d < (0:ℝ), HasDerivAt f d r) :
    f e < f 0 := by
  have hD (r : ℝ) (hr : r ∈ Ioc (0:ℝ) e) : DifferentiableAt ℝ f r :=
    (h r hr).choose_spec.2.differentiableAt
  have hC : ContinuousOn f (Icc (0:ℝ) e) := by
    intro r hr
    rcases hr.1.eq_or_lt with h0 | h'
    · exact h0 ▸ hc.continuousWithinAt
    exact (hD _ ⟨h',hr.2⟩).continuousAt.continuousWithinAt
  obtain ⟨r,hr,hs⟩ := exists_deriv_eq_slope f he hC
    (fun t ht => (hD _ ⟨ht.1,ht.2.le⟩).differentiableWithinAt)
  obtain ⟨d,hd,hf⟩ := h r ⟨hr.1,hr.2.le⟩
  rw [hf.deriv,sub_zero] at hs
  have hh := (div_lt_iff₀ he).mp (hs.symm.trans_lt hd)
  rw [zero_mul] at hh
  exact sub_neg.mp hh

end
end EMClassification
#print axioms EMClassification.joint_compact
#print axioms EMClassification.joint_self
#print axioms EMClassification.JointFirst.neg
#print axioms EMClassification.eventually_segment
#print axioms EMClassification.decrease_on_segment
