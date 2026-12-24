import CAUSAL_ACTUAL_COVER_STRICT_REACH
import CAUSAL_POSITIVE_AFFINE_PIECE_R3
import CHRONOLOGY_NORMALIZED_ACTUAL_INTERVAL_R2

open Set
namespace EMClassification

variable {M Y : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace Y]

/-- Restricting a lifted timelike piece preserves the original strict
inequality and the actual lift, using a common affine clock. -/
theorem actualCoverProjectedTimelikePiece_restrict
    (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (p : Y → D) (c : ℝ → M) (d : ℝ → Y)
    (hd : ContinuousOn d (Icc (0 : ℝ) 1))
    (hcd : EqOn c (fun t => (p (d t)).val) (Icc (0 : ℝ) 1))
    (hc : ContinuousOn c (Icc (0 : ℝ) 1))
    (hv : ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt RModel STModel c t ∧ FutureTimelike g V (c t) (velocity c t))
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ActualCoverProjectedTimelikePiece g V D p (d a) (d b) := by
  let α := positiveAffineCut a b
  have hαd (t : ℝ) : HasDerivAt α (b-a) t := positiveAffineCut_hasDerivAt a b t
  have hαc : Continuous α := continuous_iff_continuousAt.mpr (fun t => (hαd t).continuousAt)
  have hm : MapsTo α (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    fun _ ht => positiveAffineCut_mem_closed ha hab.le hb ht
  refine ⟨c ∘ α,d ∘ α,by simp [α,positiveAffineCut],
    by simp [α,positiveAffineCut],hd.comp hαc.continuousOn hm,
    fun _ ht => hcd (hm ht),hc.comp hαc.continuousOn hm,?_⟩
  intro t ht
  obtain ⟨hct,hvt⟩ := hv _ (positiveAffineCut_mem_open ha hab hb ht)
  refine ⟨hct.comp t (hαd t).differentiableAt.mdifferentiableAt,?_⟩
  have hscale : 0 < b-a := sub_pos.mpr hab
  rw [velocity_positiveAffineCut c a b t hct]
  change g (c (α t)) ((b-a) • velocity c (α t)) ((b-a) • velocity c (α t)) < 0 ∧
    g (c (α t)) ((b-a) • velocity c (α t)) (V (c (α t))) < 0
  obtain ⟨hvt0,hvt1⟩ := hvt
  simp only [map_smul, smul_apply, smul_eq_mul]
  exact ⟨mul_neg_of_pos_of_neg hscale
    (mul_neg_of_pos_of_neg hscale hvt0), mul_neg_of_pos_of_neg hscale hvt1⟩

/-- Peel off a last portion of the strict lifted curve inside any
neighborhood of its terminal point, without endpoint derivatives. -/
theorem actualCoverProjectedChronological_split_terminal
    (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (p : Y → D) {u b : Y}
    (h : ActualCoverProjectedChronological g V D p u b)
    (W : Set Y) (hW : IsOpen W) (hb : b ∈ W) :
    ∃ a ∈ W, ActualCoverProjectedChronological g V D p u a ∧
      ActualCoverProjectedTimelikePiece g V D p a b := by
  let R := ActualCoverProjectedTimelikePiece g V D p
  change Relation.TransGen R u b at h
  have last : ∃ v, Relation.ReflTransGen R u v ∧ R v b := by
    cases h with
    | single h1 => exact ⟨_,.refl,h1⟩
    | tail h0 h1 => exact ⟨_,h0.to_reflTransGen,h1⟩
  obtain ⟨v,hpre,c,d,h0,h1,hd,hcd,hc,hv⟩ := last
  subst v
  subst b
  obtain ⟨r,hr,hrW⟩ := chronologyLastSubinterval d W hd hW hb
  have initial := actualCoverProjectedTimelikePiece_restrict g V D p c d hd hcd hc hv
    (le_refl 0) hr.2.le hr.1
  exact ⟨d r,hrW (left_mem_Icc.mpr hr.2.le),
    Relation.TransGen.trans_right hpre (.single initial),
    actualCoverProjectedTimelikePiece_restrict g V D p c d hd hcd hc hv hr.1.le le_rfl hr.2⟩

/-- The same interior split can be made arbitrarily near the source. -/
theorem actualCoverProjectedChronological_split_initial
    (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (p : Y → D) {u b : Y}
    (h : ActualCoverProjectedChronological g V D p u b)
    (W : Set Y) (hW : IsOpen W) (hu : u ∈ W) :
    ∃ a ∈ W, ActualCoverProjectedTimelikePiece g V D p u a ∧
      ActualCoverProjectedChronological g V D p a b := by
  let R := ActualCoverProjectedTimelikePiece g V D p
  change Relation.TransGen R u b at h
  have first : ∃ v, R u v ∧ Relation.ReflTransGen R v b := by
    clear hW hu
    induction h with
    | single h1 => exact ⟨_,h1,.refl⟩
    | tail _ h1 ih =>
      obtain ⟨v,hv,hrest⟩ := ih
      exact ⟨v,hv,hrest.tail h1⟩
  obtain ⟨v,⟨c,d,h0,h1,hd,hcd,hc,hv⟩,htail⟩ := first
  subst v
  subst u
  let s := fun t : ℝ => 1-t
  have hs : MapsTo s (Icc (0:ℝ) 1) (Icc (0:ℝ) 1) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hcont : Continuous s := continuous_const.sub continuous_id
  have h1W : (d ∘ s) 1 ∈ W := by simp [s,hu]
  obtain ⟨r,hr,hrW⟩ := chronologyLastSubinterval (d ∘ s) W
    (hd.comp hcont.continuousOn hs) hW h1W
  have hr0 : 0 < s r := sub_pos.mpr hr.2
  have hr1 : s r < 1 := sub_lt_self _ hr.1
  have tail := actualCoverProjectedTimelikePiece_restrict g V D p c d hd hcd hc hv
    hr0.le le_rfl hr1
  exact ⟨d (s r),hrW (left_mem_Icc.mpr hr.2.le),
    actualCoverProjectedTimelikePiece_restrict g V D p c d hd hcd hc hv le_rfl hr1.le hr0,
    Relation.TransGen.trans_left (.single tail) htail⟩

end EMClassification
#print axioms EMClassification.actualCoverProjectedTimelikePiece_restrict
#print axioms EMClassification.actualCoverProjectedChronological_split_terminal
#print axioms EMClassification.actualCoverProjectedChronological_split_initial
