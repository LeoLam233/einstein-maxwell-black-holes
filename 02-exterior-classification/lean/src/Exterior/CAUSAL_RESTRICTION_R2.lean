import INPUT_FOUNDATION
import CAUSAL_POSITIVE_AFFINE_PIECE_R3
import Mathlib.Tactic.NormNum

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- The actual simultaneous chronological past and future of the same original
saturated end cannot omit a point on a strictly timelike link between two
points it contains. This restriction uses only actual timelike witnesses. -/
theorem chronoPastFuture_mem_of_between (g : MetricField M) (V : (x : M) → TVec x)
    (A : Set M) {p q z : M}
    (hp : p ∈ chronoPast g V A ∩ chronoFuture g V A)
    (hq : q ∈ chronoPast g V A ∩ chronoFuture g V A)
    (hpz : Chronological g V p z) (hzq : Chronological g V z q) :
    z ∈ chronoPast g V A ∩ chronoFuture g V A := by
  obtain ⟨a,ha,hap⟩ := hp.2
  obtain ⟨b,hb,hqb⟩ := hq.1
  exact ⟨⟨b,hb,Relation.TransGen.trans hzq hqb⟩,⟨a,ha,Relation.TransGen.trans hap hpz⟩⟩

/-- Restrict a true TimelikePiece and all its intermediate physical points to
the selected exterior. No weak push-up principle is needed at this step. -/
theorem timelikePieceIn_actual_chronoPastFuture (g : MetricField M) (V : (x : M) → TVec x)
    (A : Set M) (p q : ↑(chronoPast g V A ∩ chronoFuture g V A))
    (hpq : TimelikePiece g V p.val q.val) :
    CausalPieceIn g V (chronoPast g V A ∩ chronoFuture g V A) p q := by
  rcases hpq with ⟨c,h0,h1,hcont,hvel⟩
  refine ⟨c,h0,h1,?_,hcont,?_⟩
  · intro t ht
    by_cases hzero : t = 0
    · subst t
      rw [h0]
      exact p.property
    by_cases hone : t = 1
    · subst t
      rw [h1]
      exact q.property
    have hlt0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hzero)
    have hlt1 : t < 1 := lt_of_le_of_ne ht.2 hone
    have l := timelikePiece_positiveAffineCut g V c (a:=0) (b:=t)
      le_rfl hlt0 ht.2 hcont hvel
    have r := timelikePiece_positiveAffineCut g V c (a:=t) (b:=1)
      ht.1 hlt1 le_rfl hcont hvel
    rw [h0] at l
    rw [h1] at r
    exact chronoPastFuture_mem_of_between g V A p.property q.property
      (Relation.TransGen.single l) (Relation.TransGen.single r)
  · intro t ht
    obtain ⟨hd,hg,hV⟩ := hvel t ht
    exact ⟨hd,hg.le,hV⟩

/-- Every actual ambient strict chain between points in the original
chronological exterior restricts to the exact relative causal relation on it. -/
theorem chronological_to_relative_actual (g : MetricField M) (V : (x : M) → TVec x)
    (A : Set M) {p q : M} (h : Chronological g V p q)
    (hp : p ∈ chronoPast g V A ∩ chronoFuture g V A)
    (hq : q ∈ chronoPast g V A ∩ chronoFuture g V A) :
    CausalIn g V (chronoPast g V A ∩ chronoFuture g V A) ⟨p,hp⟩ ⟨q,hq⟩ := by
  change Relation.TransGen (TimelikePiece g V) p q at h
  induction h with
  | single h =>
    exact Relation.ReflTransGen.single
      (timelikePieceIn_actual_chronoPastFuture g V A ⟨p,hp⟩ ⟨_,hq⟩ h)
  | @tail m q hpm hmq ih =>
    have hm := chronoPastFuture_mem_of_between g V A hp hq hpm (Relation.TransGen.single hmq)
    exact Relation.ReflTransGen.tail (ih hm)
      (timelikePieceIn_actual_chronoPastFuture g V A ⟨m,hm⟩ ⟨q,hq⟩ hmq)

private theorem timelikeWitness_interior_nonconstant (g : MetricField M) (V : (x : M) → TVec x)
    (c : ℝ → M) (p : M)
    (hvel : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      MDifferentiableAt RModel STModel c t ∧ FutureTimelike g V (c t) (velocity c t)) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, c t ≠ p := by
  by_contra hex
  let t₀ : ℝ := 1/2
  have h₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1 := by unfold t₀; constructor <;> norm_num
  have hall : ∀ t ∈ Set.Ioo (0 : ℝ) 1, c t = p := by
    intro t ht
    by_contra h
    exact hex ⟨t,ht,h⟩
  have hloc : Filter.EventuallyEq (nhds t₀) c (fun _ => p) := by
    filter_upwards [isOpen_Ioo.mem_nhds h₀] with t ht
    exact hall t ht
  have hz : velocity c t₀ = 0 := by
    unfold velocity
    rw [hloc.mfderiv_eq (I:=RModel) (I':=STModel)]
    simp
    change (0 : TangentSpace RModel t₀ →L[ℝ] TVec (c t₀))
      (show TangentSpace RModel t₀ from (1 : ℝ)) = 0
    rfl
  have hbad := (hvel t₀ h₀).2.1
  rw [hz] at hbad
  simp at hbad

/-- Ambient strict loops at points in the original chronological exterior
contradict only its original strong-causality hypothesis. -/
theorem chronological_no_cycle_on_actual_chronoPastFuture [T2Space M]
    (g : MetricField M) (V : (x : M) → TVec x) (A : Set M)
    (strong : StronglyCausalOn g V (chronoPast g V A ∩ chronoFuture g V A))
    (p : ↑(chronoPast g V A ∩ chronoFuture g V A)) :
    ¬ Chronological g V p.val p.val := by
  intro loop
  have head : ∃ z, TimelikePiece g V p.val z ∧ Relation.ReflTransGen (TimelikePiece g V) z p.val := by
    refine Relation.TransGen.head_induction_on
      (motive := fun y _ => ∃ z, TimelikePiece g V y z ∧ Relation.ReflTransGen (TimelikePiece g V) z p.val)
      loop ?_ ?_
    · intro y hy
      exact ⟨p.val,hy,Relation.ReflTransGen.refl⟩
    · intro y z hy hz _
      exact ⟨z,hy,hz.to_reflTransGen⟩
  obtain ⟨z,⟨c,h0,h1,hcont,hvel⟩, hzp⟩ := head
  obtain ⟨t,ht,hne⟩ := timelikeWitness_interior_nonconstant g V c p.val hvel
  have hl := timelikePiece_positiveAffineCut g V c (a:=0) (b:=t) le_rfl ht.1 ht.2.le hcont hvel
  have hr := timelikePiece_positiveAffineCut g V c (a:=t) (b:=1) ht.1.le ht.2 le_rfl hcont hvel
  rw [h0] at hl
  rw [h1] at hr
  have front : Chronological g V p.val (c t) := Relation.TransGen.single hl
  have back : Chronological g V (c t) p.val := Relation.TransGen.head' hr hzp
  let q : ↑(chronoPast g V A ∩ chronoFuture g V A) :=
    ⟨c t,chronoPastFuture_mem_of_between g V A p.property p.property front back⟩
  have hqp : q ≠ p := fun e => hne (congrArg Subtype.val e)
  have hpN : p ∈ ({q}ᶜ : Set ↑(chronoPast g V A ∩ chronoFuture g V A)) := by
    simpa using Ne.symm hqp
  obtain ⟨N,_,hp,hsub,hconv⟩ := strong p _ isClosed_singleton.isOpen_compl hpN
  have hqN := hconv p hp p hp q
    (chronological_to_relative_actual g V A front p.property q.property)
    (chronological_to_relative_actual g V A back q.property p.property)
  exact (hsub hqN) (by simp)

end EMClassification

#print axioms EMClassification.chronoPastFuture_mem_of_between
#print axioms EMClassification.timelikePieceIn_actual_chronoPastFuture
#print axioms EMClassification.chronological_to_relative_actual
#print axioms EMClassification.chronological_no_cycle_on_actual_chronoPastFuture
