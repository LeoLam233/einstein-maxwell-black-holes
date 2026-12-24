import CAUSAL_ACTUAL_COVER_PROJECTED_REACH
import DOC_ACTUAL_CAUSAL_VISIT_INTERVAL

open Set
namespace EMClassification

variable {M Y : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Y]

/-- Positive affine restriction acts on both the true lifted path and
its true physical projection, using exactly the same parameter. -/
theorem actualCoverProjectedReach_orderedParameters
    (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (p : Y → D) (c : ℝ → M) (d : ℝ → Y)
    (hd : ContinuousOn d (Icc (0 : ℝ) 1))
    (hcd : EqOn c (fun t => (p (d t)).val) (Icc (0 : ℝ) 1))
    (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hv : ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt RModel STModel c t ∧ FutureCausal g V (c t) (velocity c t))
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (h : a ≤ b) :
    ActualCoverProjectedReach g V D p (d a) (d b) := by
  by_cases he : a = b
  · subst b
    exact Relation.ReflTransGen.refl
  have hab := lt_of_le_of_ne h he
  let α := positiveAffineCut a b
  have hαd (t : ℝ) : HasDerivAt α (b-a) t := positiveAffineCut_hasDerivAt a b t
  have hαc : Continuous α := continuous_iff_continuousAt.mpr (fun t => (hαd t).continuousAt)
  have hm : MapsTo α (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    fun _ ht => positiveAffineCut_mem_closed ha.1 h hb.2 ht
  apply Relation.ReflTransGen.single
  refine ⟨c ∘ α,d ∘ α,by simp [α,positiveAffineCut],
    by simp [α,positiveAffineCut],hd.comp hαc.continuousOn hm,
    fun _ ht => hcd (hm ht),hc.comp hαc.continuousOn hm,?_⟩
  intro t ht
  obtain ⟨hct,hvt⟩ := hv _ (positiveAffineCut_mem_open ha.1 hab hb.2 ht)
  refine ⟨hct.comp t (hαd t).differentiableAt.mdifferentiableAt,?_⟩
  have hscale : 0 < b-a := sub_pos.mpr hab
  rw [velocity_positiveAffineCut c a b t hct]
  change g (c (α t)) ((b-a) • velocity c (α t)) ((b-a) • velocity c (α t)) ≤ 0 ∧
    g (c (α t)) ((b-a) • velocity c (α t)) (V (c (α t))) < 0
  obtain ⟨hvt0,hvt1⟩ := hvt
  simp only [map_smul, smul_apply, smul_eq_mul]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos hscale.le
    (mul_nonpos_of_nonneg_of_nonpos hscale.le hvt0), mul_neg_of_pos_of_neg hscale hvt1⟩

end EMClassification

#print axioms EMClassification.actualCoverProjectedReach_orderedParameters
