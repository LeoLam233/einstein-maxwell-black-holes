import INPUT_FOUNDATION
import CAUSAL_POSITIVE_AFFINE_PIECE_R3
import Mathlib.Tactic.Linarith

open Set

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Cut a true relative causal piece while preserving the weak null inequality
and strict future sign. -/
theorem causalPieceIn_actualPositiveAffineCut
    (g : MetricField M) (V : (x : M) → TVec x) (D : Set M)
    (c : ℝ → M) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hmap : MapsTo c (Icc (0 : ℝ) 1) D)
    (hcont : ContinuousOn c (Icc (0 : ℝ) 1))
    (hjet : ∀ s ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt RModel STModel c s ∧ FutureCausal g V (c s) (velocity c s)) :
    CausalPieceIn g V D ⟨c a, hmap ⟨ha, hab.le.trans hb⟩⟩
      ⟨c b, hmap ⟨ha.trans hab.le, hb⟩⟩ := by
  let α := positiveAffineCut a b
  have hαd (t : ℝ) : HasDerivAt α (b-a) t :=
    positiveAffineCut_hasDerivAt a b t
  have hαcont : Continuous α := continuous_iff_continuousAt.mpr
    (fun t => (hαd t).continuousAt)
  have hαclosed : MapsTo α (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    fun _ ht => positiveAffineCut_mem_closed ha hab.le hb ht
  refine ⟨c ∘ α, by simp [α, positiveAffineCut], by simp [α, positiveAffineCut],
    hmap.comp hαclosed, hcont.comp hαcont.continuousOn hαclosed, ?_⟩
  intro t ht
  obtain ⟨hc,hv⟩ := hjet _ (positiveAffineCut_mem_open ha hab hb ht)
  refine ⟨hc.comp t (hαd t).differentiableAt.mdifferentiableAt, ?_⟩
  have hscale : 0 < b-a := sub_pos.mpr hab
  rw [velocity_positiveAffineCut c a b t hc]
  change g (c (α t)) ((b-a) • velocity c (α t)) ((b-a) • velocity c (α t)) ≤ 0 ∧
    g (c (α t)) ((b-a) • velocity c (α t)) (V (c (α t))) < 0
  obtain ⟨hv₀,hv₁⟩ := hv
  simp only [map_smul, smul_apply, smul_eq_mul]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos hscale.le
    (mul_nonpos_of_nonneg_of_nonpos hscale.le hv₀), mul_neg_of_pos_of_neg hscale hv₁⟩

theorem actualRelativeCausalPiece_visit_between
    (g : MetricField M) (V : (x : M) → TVec x) (D : Set M)
    (c : ℝ → M) (hmap : MapsTo c (Icc (0 : ℝ) 1) D)
    (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hjet : ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt RModel STModel c t ∧ FutureCausal g V (c t) (velocity c t))
    (N : Set D) (hN : IsCausallyConvexIn g V D N)
    {a b t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc a b)
    (haN : (⟨c a,hmap ha⟩ : D) ∈ N) (hbN : (⟨c b,hmap hb⟩ : D) ∈ N) :
    (⟨c t,hmap ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩⟩ : D) ∈ N := by
  by_cases hta : t = a
  · subst t
    exact haN
  by_cases htb : t = b
  · subst t
    exact hbN
  have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm hta)
  have htb' : t < b := lt_of_le_of_ne ht.2 htb
  have hl := causalPieceIn_actualPositiveAffineCut g V D c ha.1 hat (ht.2.trans hb.2) hmap hc hjet
  have hr := causalPieceIn_actualPositiveAffineCut g V D c (ha.1.trans ht.1) htb' hb.2 hmap hc hjet
  exact hN _ haN _ hbN _ (Relation.ReflTransGen.single hl) (Relation.ReflTransGen.single hr)

end EMClassification

#print axioms EMClassification.causalPieceIn_actualPositiveAffineCut
#print axioms EMClassification.actualRelativeCausalPiece_visit_between
