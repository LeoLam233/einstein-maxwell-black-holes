import C30RSeatSpin.OriginalClosedPhysicalAFDecompositionExactlyPaysItsCofinalCore

/- Pin down precisely which compactness condition the actual main entry needs.
Both directions keep H, the finiteEnds and their physical maps unchanged. -/
namespace EMClassification.C30RAudit
open Set Function
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
universe u v
variable {M : Type u} {S : Type v} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def noInnerEscape (H : ClassificationInput (M:=M) (S:=S)) : Prop :=
  ∀ i : Fin H.endCount, ∃ a : ℝ, (H.finiteEnds i).R₀ < a ∧
    IsCompact (closure ((H.finiteEnds i).ι ''
      {x : SpaceModel | (H.finiteEnds i).R₀ < ‖x‖ ∧ ‖x‖ ≤ a}))

theorem exact_compactness (H : ClassificationInput (M:=M) (S:=S)) :
    H.HasOneOriginalClosedPhysicalAFDecomposition ↔ noInnerEscape H := by
  let : T2Space M := H.hausdorff
  constructor
  · intro hc
    obtain ⟨a, ha, hK⟩ :=
      H.the_same_compact_part_and_original_closed_AF_charts_are_equivalent_to_the_original_cofinal_compact_core.mp hc
    intro i
    refine ⟨a i, ha i, hK.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ hK.isClosed)⟩
    rintro _ ⟨x, ⟨hx,hxa⟩,rfl⟩
    refine ⟨subset_closure ⟨(H.finiteEnds i).cutChart x,
      ((H.finiteEnds i).sameCut hx).symm⟩, ?_⟩
    intro h
    obtain ⟨j,y,hy,he⟩ := mem_iUnion.mp h
    have hy' : (H.finiteEnds j).R₀ < ‖y‖ := (ha j).trans hy
    by_cases eq : j = i
    · subst j
      have hxx := (H.finiteEnds i).embedded.injective
        (show (H.finiteEnds i).ι (⟨y,hy'⟩ : {u : SpaceModel // (H.finiteEnds i).R₀ < ‖u‖}).val =
          (H.finiteEnds i).ι (⟨x,hx⟩ : {u : SpaceModel // (H.finiteEnds i).R₀ < ‖u‖}).val from he)
      have hxy : y = x := congrArg Subtype.val hxx
      exact (not_le_of_gt (hxy ▸ hy)) hxa
    · exact Set.disjoint_left.mp (H.end_tails_disjoint eq) ⟨y,hy',he⟩ ⟨x,hx,rfl⟩
  · intro h
    choose a ha hK using h
    let B (i : Fin H.endCount) := (H.finiteEnds i).ι ''
      {x : SpaceModel | (H.finiteEnds i).R₀ < ‖x‖ ∧ ‖x‖ ≤ a i}
    refine ⟨a, H.compact_part ∪ ⋃ i, closure (B i), ha,
      H.compact_part_compact.union (isCompact_iUnion hK), ?_⟩
    have inTail (i : Fin H.endCount) : endTail (H.finiteEnds i).ι (H.finiteEnds i).R₀ ⊆
        closure (range H.cut.inclusion) := by
      rw [H.cover_closure]
      intro y hy
      exact Or.inr (mem_iUnion.mpr ⟨i,hy⟩)
    ext p
    constructor
    · intro hp
      rw [H.cover_closure] at hp
      rcases hp with hcp | ht
      · exact Or.inl (Or.inl hcp)
      obtain ⟨i,x,hx,ex⟩ := mem_iUnion.mp ht
      rcases le_total ‖x‖ (a i) with hi | hi
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i,subset_closure ⟨x,⟨hx,hi⟩,ex⟩⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨i,x,hi,ex⟩)
    · rintro ((hp | hp) | hp)
      · rw [H.cover_closure]
        exact Or.inl hp
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
        have incl : B i ⊆ closure (range H.cut.inclusion) := by
          rintro _ ⟨y,hy,rfl⟩
          exact inTail i ⟨y,hy.1,rfl⟩
        exact closure_minimal incl isClosed_closure hi
      · obtain ⟨i,x,hx,ex⟩ := mem_iUnion.mp hp
        exact inTail i ⟨x,(ha i).trans_le hx,ex⟩

/-- A chart continuous on the complement of the open ball at its inner cut
suffices. It need only agree with the given map on the open exterior. -/
theorem from_closed_representatives (H : ClassificationInput (M:=M) (S:=S))
    (h : ∀ i : Fin H.endCount, ∃ f : SpaceModel → M,
      ContinuousOn f {x | (H.finiteEnds i).R₀ ≤ ‖x‖} ∧
      EqOn f (H.finiteEnds i).ι {x | (H.finiteEnds i).R₀ < ‖x‖}) :
    H.HasOneOriginalClosedPhysicalAFDecomposition := by
  let : T2Space M := H.hausdorff
  apply (exact_compactness H).mpr
  intro i
  obtain ⟨f,hf,hg⟩ := h i
  let R := (H.finiteEnds i).R₀
  refine ⟨R+1, lt_add_one R, ?_⟩
  let B := {x : SpaceModel | R ≤ ‖x‖ ∧ ‖x‖ ≤ R+1}
  have hB : IsCompact B := by
    refine (isCompact_closedBall (0 : SpaceModel) (R+1)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.2
  have hC := hB.image_of_continuousOn (hf.mono fun _ hx => hx.1)
  apply hC.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hC.isClosed
  rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
  exact ⟨x,⟨hx.le,hx'⟩,hg hx⟩

/-- The radial obstruction as a bare topological statement. No spacetime premise is asserted. -/
theorem open_radial_countertest (b : ℝ) (hb : 1 < b) :
    ¬ IsCompact {r : Set.Ioi (1:ℝ) | r.val ≤ b} := by
  intro h
  obtain ⟨r,hr,hmin⟩ := h.exists_isMinOn
    (show {r : Set.Ioi (1:ℝ) | r.val ≤ b}.Nonempty from ⟨⟨b,hb⟩,show b ≤ b from le_rfl⟩)
    continuous_subtype_val.continuousOn
  have h1 : 1 < r.val := r.property
  have h2 : r.val ≤ b := hr
  let s : Set.Ioi (1:ℝ) := ⟨(r.val+1)/2, by rw [mem_Ioi]; linarith⟩
  have hs : r.val ≤ (r.val+1)/2 := hmin (show s ∈ {r : Set.Ioi (1:ℝ) | r.val ≤ b}
    from (show (r.val+1)/2 ≤ b by linarith))
  linarith

#print axioms exact_compactness
#print axioms from_closed_representatives
#print axioms open_radial_countertest
end
end EMClassification.C30RAudit
