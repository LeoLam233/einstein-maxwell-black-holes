import C30RClosedEnds
import DOC_ACTUAL_FAR_ORBIT_TAIL_PATH_CONNECTED
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Order.Filter.Ultrafilter.Basic

/- No new end compactification or metric completion is assumed. We use the very
   TopologicalEnd of INPUT_FOUNDATION, applied to the original closed cut. -/
namespace EMClassification.OriginalCutEnds
open Set Filter Topology Function
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

section EndTopology
variable {X : Type*} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
  [LocallyConnectedSpace X] [WeaklyLocallyCompactSpace X]

/-- Only finitely many components outside K are needed to cover all points
sufficiently far out. Use the frontier of a compact neighbourhood of K. -/
theorem finite_exterior_cover {K : Set X} (hk : IsCompact K) (hne : K.Nonempty) :
    ∃ (L : Set X) (t : Finset X), IsCompact L ∧
      Lᶜ ⊆ ⋃ x ∈ t, connectedComponentIn Kᶜ x := by
  classical
  obtain ⟨L,hL,hKL⟩ := exists_compact_superset hk
  let B := L ∩ (interior L)ᶜ
  let C (x : X) := connectedComponentIn Kᶜ x
  have hB : IsCompact B := hL.inter_right isOpen_interior.isClosed_compl
  have ho (x : X) : IsOpen (C x) := hk.isClosed.isOpen_compl.connectedComponentIn
  have hb : B ⊆ ⋃ x, C x := by
    intro x hx
    exact mem_iUnion.mpr ⟨x, mem_connectedComponentIn (fun a => hx.2 (hKL a))⟩
  obtain ⟨t,ht⟩ := hB.elim_finite_subcover C ho hb
  refine ⟨L,t,hL,?_⟩
  intro x hx
  have hxk : x ∈ Kᶜ := fun h => hx (interior_subset (hKL h))
  have hxc : x ∈ C x := mem_connectedComponentIn hxk
  have hit : (C x ∩ B).Nonempty := by
    by_contra hn
    have cx : C x ⊆ Lᶜ := by
      have sub : C x ⊆ Lᶜ ∪ interior L := by
        intro y hy
        by_cases h : y ∈ L
        · exact Or.inr (by by_contra hy'; exact hn ⟨y,hy,h,hy'⟩)
        · exact Or.inl h
      exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
        hL.isClosed.isOpen_compl isOpen_interior
        (disjoint_compl_left.mono_right interior_subset) sub ⟨x,hxc,hx⟩
    have closed : closure (C x) ∩ univ ⊆ C x := by
      intro y hy
      have hyk : y ∈ Kᶜ := fun h =>
        closure_minimal (cx.trans (compl_subset_compl.mpr interior_subset))
          isOpen_interior.isClosed_compl hy.1 (hKL h)
      have hyc : y ∈ C y := mem_connectedComponentIn hyk
      obtain ⟨z,hzy,hzx⟩ := mem_closure_iff.mp hy.1 (C y) (ho y) hyc
      have eq : C x = C y :=
        (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm
      exact eq.symm ▸ hyc
    have all := isPreconnected_univ.subset_of_closure_inter_subset
      (ho x) ⟨x,mem_univ x,hxc⟩ closed
    obtain ⟨p,hp⟩ := hne
    exact connectedComponentIn_subset _ _ (all (mem_univ p)) hp
  obtain ⟨y,hy,hf⟩ := hit
  obtain ⟨z,hz,hzy⟩ := mem_iUnion₂.mp (ht hf)
  have eq : C z = C x :=
    (connectedComponentIn_eq hzy).trans (connectedComponentIn_eq hy).symm
  exact mem_iUnion₂.mpr ⟨z,hz,show x ∈ C z from eq.symm ▸ hxc⟩

/-- Every ultrafilter escaping compacta selects a compatible component at
each compact set. No assumption of finitely many components near K. -/
theorem end_of_escaping (u : Ultrafilter X) (hu : (u : Filter X) ≤ cocompact X) :
    ∃ e : TopologicalEnd X, ∀ K, e.side K ∈ u := by
  classical
  have member (K : {K : Set X // IsCompact K}) :
      ∃ x ∈ K.valᶜ, connectedComponentIn K.valᶜ x ∈ u := by
    rcases K.val.eq_empty_or_nonempty with he | hn
    · obtain ⟨x,hx⟩ := Filter.nonempty_of_mem (show K.valᶜ ∈ (u : Filter X) from
        hu K.property.compl_mem_cocompact)
      refine ⟨x,hx,?_⟩
      rw [he, compl_empty, isPreconnected_univ.connectedComponentIn (mem_univ x)]
      exact univ_mem
    obtain ⟨L,t,hL,hs⟩ := finite_exterior_cover K.property hn
    have hall : (⋃ x ∈ t, connectedComponentIn K.valᶜ x) ∈ u :=
      mem_of_superset (hu hL.compl_mem_cocompact) hs
    obtain ⟨x,_,hc⟩ := (Ultrafilter.finite_biUnion_mem_iff t.finite_toSet).mp hall
    exact ⟨x,connectedComponentIn_nonempty_iff.mp (Filter.nonempty_of_mem hc),hc⟩
  choose x hx hc using member
  refine ⟨⟨fun K => connectedComponentIn K.valᶜ (x K),
    fun K => ⟨x K,hx K,rfl⟩, ?_⟩, hc⟩
  intro K L h
  obtain ⟨p,hpK,hpL⟩ := Filter.nonempty_of_mem (inter_mem (hc K) (hc L))
  rw [connectedComponentIn_eq hpL, connectedComponentIn_eq hpK]
  exact connectedComponentIn_mono p (compl_subset_compl.mpr h)

/-- A closed set is compact if each topological end has a side missing it. -/
theorem compact_of_avoids_ends {B : Set X} (hb : IsClosed B)
    (h : ∀ e : TopologicalEnd X, ∃ K, e.side K ⊆ Bᶜ) : IsCompact B := by
  by_contra hn
  let l := cocompact X ⊓ 𝓟 B
  have : NeBot l := by
    apply neBot_iff.mpr
    intro d
    obtain ⟨K,hK,hc⟩ := (disjoint_cocompact_left (𝓟 B)).mp (disjoint_iff.mpr d)
    exact hn (hc.of_isClosed_subset hb (mem_principal.mp hK))
  let u := Ultrafilter.of l
  have hu : (u : Filter X) ≤ l := Ultrafilter.of_le l
  obtain ⟨e,he⟩ := end_of_escaping u (hu.trans inf_le_left)
  obtain ⟨K,hK⟩ := h e
  have huB : B ∈ u := (hu.trans inf_le_right) (mem_principal.mpr subset_rfl)
  obtain ⟨x,hx,hy⟩ := Filter.nonempty_of_mem (inter_mem (he K) huB)
  exact hK hx hy
end EndTopology



section CutTopology
universe u v
variable {M : Type u} {S : Type v} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  (H : ClassificationInput (M:=M) (S:=S))

abbrev ClosedCut := {p : M // p ∈ closure (range H.cut.inclusion)}
abbrev CutEnd := TopologicalEnd (ClosedCut H)
abbrev CutCompact := {K : Set (ClosedCut H) // IsCompact K}
def far (i : Fin H.endCount) (a : ℝ) : Set (ClosedCut H) :=
  Subtype.val ⁻¹' endTail (H.finiteEnds i).ι a

/-- A chart represents this end in the usual direction from a late tail
into each chosen component, as in the project's IsDistinguishedOrbitEnd. -/
def represents (e : CutEnd H) (i : Fin H.endCount) : Prop :=
  ∀ K, ∃ a : ℝ, (H.finiteEnds i).R₀ < a ∧ far H i a ⊆ e.side K

def allDirectionsListed : Prop := ∀ e : CutEnd H, ∃ i, represents H e i

/-- This apparently weaker variant asks only that every selected side be
hit arbitrarily far out in a single chart (one index for each end). -/
def meetsCofinally : Prop :=
  ∀ e : CutEnd H, ∃ i, ∀ (K : CutCompact H) (b : ℝ),
    (e.side K ∩ far H i b).Nonempty

private theorem compact_back {B : Set M} (hb : IsCompact B) :
    IsCompact ((Subtype.val : ClosedCut H → M) ⁻¹' B) :=
  isClosed_closure.isClosedEmbedding_subtypeVal.isCompact_preimage hb

private theorem far_open {i : Fin H.endCount} {a : ℝ} (ha : (H.finiteEnds i).R₀ < a) :
    IsOpen (far H i a) :=
  H.each_true_original_late_AF_tail_is_open_in_the_same_old_closure_without_a_cofinal_core_input i a ha

private theorem end_side (e : CutEnd H) (K : CutCompact H) :
    (e.side K).Nonempty ∧ IsPreconnected (e.side K) ∧ e.side K ⊆ K.valᶜ := by
  obtain ⟨x,hx,eq⟩ := e.component K
  rw [eq]
  exact ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn,
    connectedComponentIn_subset _ _⟩

/-- Local control uses just the open chart and its embedding. The other
original sites are excluded by the given disjointness of sites. -/
private theorem window {p : ClosedCut H} {i : Fin H.endCount}
    {x : SpaceModel} (hx : (H.finiteEnds i).R₀ < ‖x‖) (hp : (H.finiteEnds i).ι x = p.val)
    {b : ℝ} (hb : ‖x‖ < b) :
    ∃ O : Set (ClosedCut H), IsOpen O ∧ p ∈ O ∧
      ∀ (j : Fin H.endCount) (y : SpaceModel), (H.finiteEnds j).R₀ < ‖y‖ →
        ∀ q ∈ O, (H.finiteEnds j).ι y = q.val → j = i ∧ ‖y‖ < b := by
  let E := H.finiteEnds i
  let D := {y : SpaceModel // E.R₀ < ‖y‖}
  let f := fun y : D => E.ι y.val
  have ho : IsOpen {y : D | ‖y.val‖ < b} :=
    isOpen_lt continuous_subtype_val.norm continuous_const
  have hi : @IsOpen D (TopologicalSpace.induced f inferInstance) {y | ‖y.val‖ < b} :=
    E.embedded.isInducing.eq_induced ▸ ho
  obtain ⟨U,hu,hv⟩ := isOpen_induced_iff.mp hi
  have hpu : p.val ∈ U := by
    rw [← hp]
    change (⟨x,hx⟩ : D) ∈ f ⁻¹' U
    rw [hv]
    exact hb
  obtain ⟨a,ha,hax⟩ := exists_between hx
  refine ⟨far H i a ∩ Subtype.val ⁻¹' U,
    (far_open H ha).inter (hu.preimage continuous_subtype_val),
    ⟨⟨x,hax,hp⟩,hpu⟩,?_⟩
  rintro j y hy q ⟨hq,hqu⟩ he
  have ji : j = i := by
    by_contra hji
    obtain ⟨z,hz,heq⟩ := hq
    exact disjoint_left.mp (H.end_tails_disjoint hji) ⟨y,hy,he⟩ ⟨z,ha.trans hz,heq⟩
  subst j
  have mem : (⟨y,hy⟩ : D) ∈ f ⁻¹' U := by
    change (H.finiteEnds i).ι y ∈ U
    rw [he]
    exact hqu
  rw [hv] at mem
  exact ⟨rfl,mem⟩

/-- The full open-tail cover is used only away from the compact part.
Every cluster of the late tails there is in a late tail or on a cut sphere. -/
private theorem one_compact_separator (a : Fin H.endCount → ℝ)
    (ha : ∀ i, (H.finiteEnds i).R₀ < a i) :
    ∃ K : CutCompact H, closure (⋃ i, far H i (a i)) ∩ K.valᶜ ⊆ ⋃ i, far H i (a i) := by
  let A (i : Fin H.endCount) := (H.finiteEnds i).ι ''
    {x : SpaceModel | a i ≤ ‖x‖ ∧ ‖x‖ ≤ a i}
  have hA (i) : IsCompact (A i) :=
    (H.other_end_actualAFAnnulus_compactImages (H.finiteEnds i) (B:=a i) (ha i)).2.1
  refine ⟨⟨_,compact_back H (H.compact_part_compact.union (isCompact_iUnion hA))⟩,?_⟩
  intro p h
  have nc : p.val ∉ H.compact_part := fun hc => h.2 (Or.inl hc)
  have cover := H.cover_closure.subset p.property
  obtain ⟨i,x,hx,he⟩ := mem_iUnion.mp (Or.resolve_left cover nc)
  rcases lt_trichotomy ‖x‖ (a i) with hlt|heq|hgt
  · obtain ⟨O,ho,hp,hf⟩ := window H (p:=p) (i:=i) hx he hlt
    obtain ⟨q,hq,hq'⟩ := mem_closure_iff.mp h.1 O ho hp
    obtain ⟨j,y,hy,ey⟩ := mem_iUnion.mp hq'
    obtain ⟨rfl,hys⟩ := hf j y ((ha j).trans hy) q hq ey
    exact False.elim (not_lt.mpr hys.le hy)
  · exact False.elim (h.2 (Or.inr (mem_iUnion.mpr ⟨i,x,⟨heq.ge,heq.le⟩,he⟩)))
  · exact mem_iUnion.mpr ⟨i,x,hgt,he⟩

theorem closed_of_hits (hm : meetsCofinally H) :
    H.HasOneOriginalClosedPhysicalAFDecomposition := by
  let : T2Space M := H.hausdorff
  let : ChartedSpace (EuclideanHalfSpace 3) (ClosedCut H) :=
    Classical.choice H.closure_with_boundary
  let : LocallyConnectedSpace (ClosedCut H) :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) _
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  let : LocallyCompactSpace (ClosedCut H) :=
    isClosed_closure.locallyCompactSpace
  let : PreconnectedSpace (ClosedCut H) :=
    Subtype.preconnectedSpace H.cut.connected.isPreconnected.closure
  let a := fun i => (H.finiteEnds i).R₀ + 1
  have ha (i) : (H.finiteEnds i).R₀ < a i := lt_add_one _
  let U := ⋃ i, far H i (a i)
  have ho : IsOpen U := isOpen_iUnion fun i => far_open H (ha i)
  obtain ⟨K,hK⟩ := one_compact_separator H a ha
  have hc : IsCompact Uᶜ := by
    apply compact_of_avoids_ends ho.isClosed_compl
    intro e
    obtain ⟨i,h⟩ := hm e
    obtain ⟨x,hxs,hxt⟩ := h K (a i)
    obtain ⟨_,hpre,hcomp⟩ := end_side H e K
    refine ⟨K,?_⟩
    rw [compl_compl]
    exact hpre.subset_of_closure_inter_subset ho
      ⟨x,hxs,mem_iUnion.mpr ⟨i,hxt⟩⟩ (fun _ hp => hK ⟨hp.1,hcomp hp.2⟩)
  apply H.the_same_compact_part_and_original_closed_AF_charts_are_equivalent_to_the_original_cofinal_compact_core.mpr
  refine ⟨a,ha,?_⟩
  have eq : closure (range H.cut.inclusion) \ (⋃ i,endTail (H.finiteEnds i).ι (a i)) =
      (Subtype.val : ClosedCut H → M) '' Uᶜ := by
    ext p
    constructor
    · intro hp
      refine ⟨⟨p,hp.1⟩,?_,rfl⟩
      intro hh
      obtain ⟨i,hi⟩ := mem_iUnion.mp hh
      exact hp.2 (mem_iUnion.mpr ⟨i,hi⟩)
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x.property,?_⟩
      intro hh
      obtain ⟨i,hi⟩ := mem_iUnion.mp hh
      exact hx (mem_iUnion.mpr ⟨i,hi⟩)
  rw [eq]
  exact hc.image continuous_subtype_val


private theorem far_nonempty (i : Fin H.endCount) (a : ℝ)
    (ha : (H.finiteEnds i).R₀ < a) : (far H i a).Nonempty := by
  obtain ⟨x,hx⟩ := (actualFarSpatialTail_pathConnected a
    ((H.finiteEnds i).R₀_pos.trans ha).le).isConnected.nonempty
  have hs : (H.finiteEnds i).ι x ∈ closure (range H.cut.inclusion) :=
    subset_closure ⟨(H.finiteEnds i).cutChart x,
      ((H.finiteEnds i).sameCut (ha.trans hx)).symm⟩
  exact ⟨⟨_,hs⟩,x,hx,rfl⟩

private theorem far_anti (i : Fin H.endCount) {a b : ℝ}
    (hab : a ≤ b) : far H i b ⊆ far H i a := by
  rintro p ⟨x,hx,hp⟩
  exact ⟨x,hab.trans_lt hx,hp⟩

theorem hits_of_all (hr : allDirectionsListed H) : meetsCofinally H := by
  intro e
  obtain ⟨i,hi⟩ := hr e
  refine ⟨i,?_⟩
  intro K b
  obtain ⟨a,ha,hsub⟩ := hi K
  obtain ⟨p,hp⟩ := far_nonempty H i (max a b) (ha.trans_le (le_max_left _ _))
  exact ⟨p,hsub (far_anti H i (le_max_left _ _) hp),far_anti H i (le_max_right _ _) hp⟩

/-- Finite choice over the original labels. Failure to represent a fixed end
would supply one compact and one threshold per label. -/
theorem hits_of_closed (hc : H.HasOneOriginalClosedPhysicalAFDecomposition) :
    meetsCofinally H := by
  classical
  have core :=
    H.the_same_compact_part_and_original_closed_AF_charts_are_equivalent_to_the_original_cofinal_compact_core.mp hc
  obtain ⟨c,_,late⟩ := H.original_marked_cofinal_core_extends_to_all_later_cutoffs core
  intro e
  by_contra hn
  simp only [not_exists, not_forall] at hn
  choose K b h using hn
  let a i := max (c i) (b i)
  let V := ⋃ i, endTail (H.finiteEnds i).ι (a i)
  let B := (Subtype.val : ClosedCut H → M) ⁻¹' (closure (range H.cut.inclusion) \ V)
  have hb : IsCompact B := compact_back H (late a (fun i => le_max_left _ _))
  let L : CutCompact H := ⟨B ∪ ⋃ i, (K i).val,
    hb.union (isCompact_iUnion (fun i => (K i).property))⟩
  obtain ⟨⟨p,hp⟩,_,hL⟩ := end_side H e L
  have pv : p.val ∈ V := by
    by_contra h
    exact hL hp (Or.inl (show p ∈ B from ⟨p.property,h⟩))
  obtain ⟨i,hi⟩ := mem_iUnion.mp pv
  have ksub : (K i).val ⊆ L.val :=
    fun _ ht => Or.inr (mem_iUnion.mpr ⟨i,ht⟩)
  exact h i ⟨p,e.compatible (K i) L ksub hp,far_anti H i (le_max_right _ _) hi⟩

/-- With the original compact set removed, any remaining compact subset
sees only bounded radii, by compactness and the local chart bound. -/
private theorem bounded_off_core (B : Set (ClosedCut H)) (hb : IsCompact B)
    (hn : ∀ p ∈ B, p.val ∉ H.compact_part) :
    ∃ b : ℝ, ∀ (i : Fin H.endCount) (a : ℝ), (H.finiteEnds i).R₀ < a →
      b ≤ a → Disjoint B (far H i a) := by
  classical
  have windows (p : B) : ∃ (O : Set (ClosedCut H)) (b : ℝ), IsOpen O ∧ p.val ∈ O ∧
      ∀ (j : Fin H.endCount) (y : SpaceModel), (H.finiteEnds j).R₀ < ‖y‖ →
        ∀ q ∈ O, (H.finiteEnds j).ι y = q.val → ‖y‖ < b := by
    have cover := H.cover_closure.subset p.val.property
    obtain ⟨i,x,hx,he⟩ := mem_iUnion.mp (Or.resolve_left cover (hn p.val p.property))
    obtain ⟨O,ho,hp,hf⟩ := window H (p:=p.val) (i:=i) hx he (lt_add_one _)
    exact ⟨O,_,ho,hp,fun j y hy q hq ey => (hf j y hy q hq ey).2⟩
  choose U m ho hp hf using windows
  obtain ⟨t,ht⟩ := hb.elim_finite_subcover U ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hp _⟩)
  obtain ⟨b,hh⟩ := (t.finite_toSet.image m).bddAbove
  refine ⟨b,?_⟩
  intro i a ha ha'
  apply disjoint_left.mpr
  rintro p hpb ⟨x,hx,he⟩
  obtain ⟨z,hz,hzp⟩ := mem_iUnion₂.mp (ht hpb)
  have hlt := hf z i x (ha.trans hx) p hzp he
  have hmb : m z ≤ b := hh (mem_image_of_mem m hz)
  exact (not_lt.mpr (hmb.trans ha')) (hx.trans hlt)


private theorem far_preconnected (i : Fin H.endCount) {a : ℝ} (ha : (H.finiteEnds i).R₀ < a) :
    IsPreconnected (far H i a) := by
  let E := H.finiteEnds i
  let D := {x : SpaceModel | a < ‖x‖}
  have : PreconnectedSpace D := Subtype.preconnectedSpace
    (actualFarSpatialTail_pathConnected a (E.R₀_pos.trans ha).le).isConnected.isPreconnected
  have hx (x : D) : E.R₀ < ‖x.val‖ := ha.trans x.property
  let f : D → ClosedCut H := fun x =>
    ⟨E.ι x.val,subset_closure ⟨E.cutChart x.val,(E.sameCut (hx x)).symm⟩⟩
  have fc : Continuous f :=
    (E.smooth.continuousOn.comp_continuous continuous_subtype_val hx).subtype_mk _
  have eq : far H i a = range f := by
    ext x
    constructor
    · rintro ⟨z,hz,eq⟩
      exact ⟨⟨z,hz⟩,Subtype.ext eq⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
  rw [eq]
  exact isPreconnected_range fc

/-- The weak intersection test supplies genuinely cofinal inclusion. A compact
frontier outside the core cannot keep meeting farther and farther tail charts. -/
theorem all_of_hits (hm : meetsCofinally H) : allDirectionsListed H := by
  let : T2Space M := H.hausdorff
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  let : LocallyCompactSpace (ClosedCut H) := isClosed_closure.locallyCompactSpace
  intro e
  obtain ⟨i,hi⟩ := hm e
  refine ⟨i,?_⟩
  intro K
  obtain ⟨L,hL,hsub⟩ := exists_compact_superset
    (K.property.union (compact_back H H.compact_part_compact))
  let B := L ∩ (interior L)ᶜ
  have hb : IsCompact B := hL.inter_right isOpen_interior.isClosed_compl
  have hn (p) (hp : p ∈ B) : p.val ∉ H.compact_part :=
    fun h => hp.2 (hsub (Or.inr h))
  obtain ⟨b,hh⟩ := bounded_off_core H B hb hn
  let a := max b ((H.finiteEnds i).R₀ + 1)
  have ha : (H.finiteEnds i).R₀ < a := (lt_add_one _).trans_le (le_max_right _ _)
  have hd := hh i a ha (le_max_left _ _)
  let T := far H i a
  have ht := far_preconnected H i ha
  have hUL : T ⊆ Lᶜ ∪ interior L := by
    intro x hx
    by_cases h : x ∈ L
    · exact Or.inr (by by_contra hc; exact disjoint_left.mp hd ⟨h,hc⟩ hx)
    · exact Or.inl h
  let KL : CutCompact H := ⟨L,hL⟩
  obtain ⟨p,hp,hpt⟩ := hi KL a
  have hpL : p ∈ Lᶜ := (end_side H e KL).2.2 hp
  have outside : T ⊆ Lᶜ := ht.subset_left_of_subset_union
    hL.isClosed.isOpen_compl isOpen_interior
    (disjoint_compl_left.mono_right interior_subset) hUL ⟨p,hpt,hpL⟩
  have hkl : K.val ⊆ KL.val := fun _ hx => interior_subset (hsub (Or.inl hx))
  have hinc : T ⊆ e.side KL := by
    obtain ⟨x,_,he⟩ := e.component KL
    rw [he] at hp ⊢
    rw [connectedComponentIn_eq hp]
    exact ht.subset_connectedComponentIn hpt outside
  exact ⟨a,ha,hinc.trans (e.compatible K KL hkl)⟩

theorem closed_iff_all_directions :
    H.HasOneOriginalClosedPhysicalAFDecomposition ↔ allDirectionsListed H :=
  ⟨fun h => all_of_hits H (hits_of_closed H h),fun h => closed_of_hits H (hits_of_all H h)⟩

theorem closed_iff_meets :
    H.HasOneOriginalClosedPhysicalAFDecomposition ↔ meetsCofinally H :=
  ⟨hits_of_closed H,closed_of_hits H⟩

theorem inner_iff_all_directions : noInnerEscape H ↔ allDirectionsListed H :=
  (exact_compactness H).symm.trans (closed_iff_all_directions H)

/-- One chart cannot point to two topological ends. -/
theorem same_direction {e d : CutEnd H} {i : Fin H.endCount}
    (he : represents H e i) (hd : represents H d i) : e = d := by
  have eq : e.side = d.side := by
    funext K
    obtain ⟨a,ha,hs⟩ := he K
    obtain ⟨b,_,ht⟩ := hd K
    obtain ⟨p,hp⟩ := far_nonempty H i (max a b) (ha.trans_le (le_max_left _ _))
    have hpe := hs (far_anti H i (le_max_left _ _) hp)
    have hpd := ht (far_anti H i (le_max_right _ _) hp)
    obtain ⟨x,_,hx⟩ := e.component K
    obtain ⟨y,_,hy⟩ := d.component K
    rw [hx] at hpe ⊢
    rw [hy] at hpd ⊢
    exact (connectedComponentIn_eq hpe).trans (connectedComponentIn_eq hpd).symm
  cases e
  cases d
  congr

/-- A fixed end cannot use two different indices when all directions are listed. -/
theorem same_index (hall : allDirectionsListed H) {e : CutEnd H}
    {i j : Fin H.endCount} (hi : represents H e i) (hj : represents H e j) : i = j := by
  have hc := (closed_iff_all_directions H).mpr hall
  obtain ⟨a,ha,hK⟩ :=
    H.the_same_compact_part_and_original_closed_AF_charts_are_equivalent_to_the_original_cofinal_compact_core.mp hc
  let K : CutCompact H := ⟨_,compact_back H hK⟩
  let V := ⋃ k ∈ ({i} : Set (Fin H.endCount))ᶜ, far H k (a k)
  have hv : IsOpen V := isOpen_biUnion fun k _ => far_open H (ha k)
  have hd : Disjoint (far H i (a i)) V := by
    apply disjoint_left.mpr
    rintro p ⟨x,hx,he⟩ hp
    obtain ⟨k,hk,y,hy,he'⟩ := mem_iUnion₂.mp hp
    have hki : k ≠ i := hk
    exact disjoint_left.mp (H.end_tails_disjoint hki) ⟨y,(ha k).trans hy,he'⟩
      ⟨x,(ha i).trans hx,he⟩
  obtain ⟨_,hpre,hs⟩ := end_side H e K
  have cover : e.side K ⊆ far H i (a i) ∪ V := by
    intro p hp
    have hu : p.val ∈ ⋃ k, endTail (H.finiteEnds k).ι (a k) :=
      by by_contra h; exact hs hp ⟨p.property,h⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hu
    by_cases eq : k = i
    · subst k
      exact Or.inl hk
    exact Or.inr (mem_iUnion₂.mpr ⟨k,eq,hk⟩)
  have hit (k : Fin H.endCount) (h : represents H e k) :
      (e.side K ∩ far H k (a k)).Nonempty := by
    obtain ⟨b,hb,hf⟩ := h K
    obtain ⟨p,hp⟩ := far_nonempty H k (max b (a k)) (hb.trans_le (le_max_left _ _))
    exact ⟨p,hf (far_anti H k (le_max_left _ _) hp),far_anti H k (le_max_right _ _) hp⟩
  have sub := hpre.subset_left_of_subset_union (far_open H (ha i)) hv hd cover (hit i hi)
  obtain ⟨q,hq,hq'⟩ := hit j hj
  by_contra hne
  exact disjoint_left.mp hd (sub hq) (mem_iUnion₂.mpr ⟨j,Ne.symm hne,hq'⟩)

/-- The distinct ends so covered inject into the finite given chart list. -/
theorem finite_closed_cut_ends (hall : allDirectionsListed H) :
    Finite (CutEnd H) ∧ ∀ e : CutEnd H, ∃! i, represents H e i := by
  choose f hf using hall
  exact ⟨Finite.of_injective f (fun e d eq =>
    same_direction H (hf e) (show represents H d (f e) by rw [eq]; exact hf d)),
    fun e => ⟨f e,hf e,fun i hi => same_index H (fun d => ⟨f d,hf d⟩) hi (hf e)⟩⟩

/-- In the original input the end clause of (iii) and the cofinal compact
core are equivalent, using the very same cut, labels and end charts. -/
theorem hypothesis_iii_iff_cofinal_core :
    allDirectionsListed H ↔ H.OriginalMarkedCofinalCore :=
  (closed_iff_all_directions H).symm.trans
    H.the_same_compact_part_and_original_closed_AF_charts_are_equivalent_to_the_original_cofinal_compact_core

/-- Supply the existing geometric interface directly from the end clause of (iii). -/
theorem closed_of_hypothesis_iii (h : allDirectionsListed H) :
    H.HasOneOriginalClosedPhysicalAFDecomposition :=
  H.the_same_compact_part_and_original_closed_AF_charts_are_equivalent_to_the_original_cofinal_compact_core.mpr
    ((hypothesis_iii_iff_cofinal_core H).mp h)

end CutTopology
end
end EMClassification.OriginalCutEnds
