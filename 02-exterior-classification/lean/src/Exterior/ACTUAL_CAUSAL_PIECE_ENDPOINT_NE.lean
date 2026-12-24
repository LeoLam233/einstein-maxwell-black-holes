import DOC_ACTUAL_RELATIVE_CAUSAL_ANTISYMM
import DOC_ACTUAL_CAUSAL_VISIT_INTERVAL
import Mathlib.Tactic.NormNum

open Set
namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

private theorem actualCausalWitness_interior_nonconstant
    (g : MetricField M) (V : (x : M) → TVec x) (c : ℝ → M) (p : M)
    (hvel : ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt RModel STModel c t ∧ FutureCausal g V (c t) (velocity c t)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, c t ≠ p := by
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
  have hbad := (hvel t₀ h₀).2.2
  rw [hz] at hbad
  simp at hbad

/-- A genuine future-causal piece cannot return to its start in the
strongly causal exterior. This matters at zero arrival time: acausality
may identify its two *projected* endpoints, but cannot collapse a
nontrivial lifted causal connector to a reflexive one. -/
theorem actualRelativeCausalPiece_endpoint_ne [T2Space M]
    (g : MetricField M) (V : (x : M) → TVec x) (D : Set M)
    (hs : StronglyCausalOn g V D) {x y : D}
    (hp : CausalPieceIn g V D x y) : x ≠ y := by
  intro he
  subst y
  obtain ⟨c,h0,h1,hm,hc,hv⟩ := hp
  obtain ⟨t,ht,hne⟩ := actualCausalWitness_interior_nonconstant g V c x.val hv
  let z : D := ⟨c t,hm (Ioo_subset_Icc_self ht)⟩
  have hl := causalPieceIn_actualPositiveAffineCut g V D c le_rfl ht.1 ht.2.le hm hc hv
  have hr := causalPieceIn_actualPositiveAffineCut g V D c ht.1.le ht.2 le_rfl hm hc hv
  have h0' : (⟨c 0,hm ⟨le_rfl,zero_le_one⟩⟩ : D) = x := Subtype.ext h0
  have h1' : (⟨c 1,hm ⟨zero_le_one,le_rfl⟩⟩ : D) = x := Subtype.ext h1
  have hL : CausalPieceIn g V D x z := h0' ▸ hl
  have hR : CausalPieceIn g V D z x := h1' ▸ hr
  have hz := actualRelativeCausal_antisymm g V D hs
    (Relation.ReflTransGen.single hR) (Relation.ReflTransGen.single hL)
  exact hne (congrArg Subtype.val hz)

end EMClassification

#print axioms EMClassification.actualRelativeCausalPiece_endpoint_ne
