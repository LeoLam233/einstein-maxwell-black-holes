import CAUSAL_ACTUAL_COVER_STRICT_REACH
import DOC_CAUSAL_RESTRICTION_R2
import Mathlib.Topology.Homotopy.Lifting
import DOC_ACTUAL_UNIT_SPHERE_LIFT_R2

open Set Function
namespace EMClassification

variable {M Y : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [TopologicalSpace Y]

omit [ChartedSpace SpaceTimeModel M] in
/-- Lift the *same* interval parametrization through any chosen
event of a covering. The extension away from the unit interval is
constant at the corresponding endpoint. -/
theorem actualCover_real_lift {D : Set M} (p : Y → D) (hp : IsCoveringMap p)
    {c : ℝ → M} (hc : ContinuousOn c (Icc (0:ℝ) 1))
    (hm : MapsTo c (Icc (0:ℝ) 1) D) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (a : Y) (ha : (p a).val = c u) :
    ∃ d : ℝ → Y, d u = a ∧ Continuous d ∧
      EqOn c (fun t => (p (d t)).val) (Icc (0:ℝ) 1) := by
  let f : Icc (0:ℝ) 1 → D := fun t => ⟨c t.val,hm t.property⟩
  have hf : Continuous f :=
    (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  let F : C(ℝ, D) := ⟨IccExtend zero_le_one f,continuous_IccExtend_iff.mpr hf⟩
  have hF (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (F t).val = c t := by
    change (IccExtend zero_le_one f t).val = c t
    rw [IccExtend_of_mem zero_le_one f ht]
  have he : p a = F u := Subtype.ext (ha.trans (hF u hu).symm)
  obtain ⟨d,⟨hdu,hd⟩,_⟩ := hp.existsUnique_continuousMap_lifts F u a he
  refine ⟨d,hdu,d.continuous,?_⟩
  intro t ht
  exact (hF t ht).symm.trans (congrArg Subtype.val (congrFun hd t).symm)

/-- Lifting timelike chains in either direction, with either
endpoint prescribed, is a composable property. -/
def ActualStrictLiftPair (g : MetricField M) (V : (x : M) → TVec x)
    (D : Set M) (p : Y → D) (x y : M) : Prop :=
  let C := ActualCoverProjectedChronological g V D p
  (∀ a : Y, (p a).val = x → ∃ b : Y, (p b).val = y ∧ C a b) ∧
  (∀ b : Y, (p b).val = y → ∃ a : Y, (p a).val = x ∧ C a b)

theorem ActualStrictLiftPair.trans {g : MetricField M} {V : (x : M) → TVec x}
    {D : Set M} {p : Y → D} {x y z : M}
    (f : ActualStrictLiftPair g V D p x y) (h : ActualStrictLiftPair g V D p y z) :
    ActualStrictLiftPair g V D p x z := by
  constructor
  · intro a ha
    obtain ⟨b,hb,hab⟩ := f.1 a ha
    obtain ⟨c,hc,hbc⟩ := h.1 b hb
    exact ⟨c,hc,Relation.TransGen.trans hab hbc⟩
  · intro c hc
    obtain ⟨b,hb,hbc⟩ := h.2 c hc
    obtain ⟨a,ha,hab⟩ := f.2 b hb
    exact ⟨a,ha,Relation.TransGen.trans hab hbc⟩

theorem actualStrictLiftPiece (g : MetricField M) (V : (x : M) → TVec x)
    (A : Set M) (p : Y → ↑(chronoPast g V A ∩ chronoFuture g V A)) (hp : IsCoveringMap p)
    {x y : M} (h : TimelikePiece g V x y)
    (hx : x ∈ chronoPast g V A ∩ chronoFuture g V A)
    (hy : y ∈ chronoPast g V A ∩ chronoFuture g V A) :
    ActualStrictLiftPair g V _ p x y := by
  obtain ⟨c,rfl,rfl,hc,hv⟩ := h
  have hm : MapsTo c (Icc (0:ℝ) 1) (chronoPast g V A ∩ chronoFuture g V A) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h|h
    · exact h ▸ hx
    rcases eq_or_lt_of_le ht.2 with e|e
    · exact e.symm ▸ hy
    exact chronoPastFuture_mem_of_between g V A hx hy
      (Relation.TransGen.single (timelikePiece_positiveAffineCut g V c le_rfl h ht.2 hc hv))
      (Relation.TransGen.single (timelikePiece_positiveAffineCut g V c ht.1 e le_rfl hc hv))
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  constructor
  · intro a ha
    obtain ⟨d,hd,h',he⟩ := actualCover_real_lift p hp hc hm h0 a ha
    exact ⟨d 1,(he h1).symm,Relation.TransGen.single ⟨c,d,hd,rfl,h'.continuousOn,he,hc,hv⟩⟩
  · intro b hb
    obtain ⟨d,hd,h',he⟩ := actualCover_real_lift p hp hc hm h1 b hb
    exact ⟨d 0,(he h0).symm,Relation.TransGen.single ⟨c,d,rfl,hd,h'.continuousOn,he,hc,hv⟩⟩

theorem actualStrictLiftChain (g : MetricField M) (V : (x : M) → TVec x)
    (A : Set M) (p : Y → ↑(chronoPast g V A ∩ chronoFuture g V A)) (hp : IsCoveringMap p)
    {x y : M} (h : Chronological g V x y)
    (hx : x ∈ chronoPast g V A ∩ chronoFuture g V A)
    (hy : y ∈ chronoPast g V A ∩ chronoFuture g V A) :
    ActualStrictLiftPair g V _ p x y := by
  change Relation.TransGen (TimelikePiece g V) x y at h
  induction h with
  | single h => exact actualStrictLiftPiece g V A p hp h hx hy
  | @tail w y h₁ h₂ ih =>
    have hw := chronoPastFuture_mem_of_between g V A hx hy h₁ (Relation.TransGen.single h₂)
    exact (ih hw).trans (actualStrictLiftPiece g V A p hp h₂ hw hy)

end EMClassification
#print axioms EMClassification.actualCover_real_lift
#print axioms EMClassification.ActualStrictLiftPair.trans
#print axioms EMClassification.actualStrictLiftPiece
#print axioms EMClassification.actualStrictLiftChain
