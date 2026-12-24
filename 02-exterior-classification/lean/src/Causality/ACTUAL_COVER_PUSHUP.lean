import CAUSAL_ACTUAL_INTERVAL_LOCAL_TO_GLOBAL
import GEODESIC_ACTUAL_NORMAL_PHYSICAL_R2
import CAUSAL_ACTUAL_COVER_FIRST_CONTACT_R2

open Set
namespace EMClassification

/-- Push-up of one small lifted link. The perturbed endpoint need
not be on the initial curve: openness of the projected sheet and
strict relation supplies a nearby lift compatible with the prefix. -/
theorem AbsorbsStrict.local_open_image
    {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    (P : Y → M) (hP : IsOpenMap P) (C : Y → Y → Prop) (K : M → M → Prop)
    (hC : IsOpen {w : Y × Y | C w.1 w.2})
    (htrans : ∀ ⦃x y z⦄, C x y → C y z → C x z)
    {W : Set Y} (hW : IsOpen W)
    (hread : ∀ x ∈ W, ∀ y ∈ W, C x y ↔ K (P x) (P y))
    {a b : Y} (ha : a ∈ W) (hb : b ∈ W)
    (hhead : ∀ U : Set M, IsOpen U → P a ∈ U → ∃ x ∈ U, K x (P b))
    (htail : ∀ U : Set M, IsOpen U → P b ∈ U → ∃ y ∈ U, K (P a) y) :
    AbsorbsStrict C a b := by
  constructor
  · intro z hz
    let Z := W ∩ {u | C z u}
    have hZ : IsOpen Z := hW.inter (hC.preimage (continuous_const.prodMk continuous_id))
    obtain ⟨_,⟨u,hu,rfl⟩,h⟩ := hhead (P '' Z) (hP _ hZ) ⟨a,⟨ha,hz⟩,rfl⟩
    exact htrans hu.2 ((hread u hu.1 b hb).mpr h)
  · intro z hz
    let Z := W ∩ {u | C u z}
    have hZ : IsOpen Z := hW.inter (hC.preimage (continuous_id.prodMk continuous_const))
    obtain ⟨_,⟨u,hu,rfl⟩,h⟩ := htail (P '' Z) (hP _ hZ) ⟨b,⟨hb,hz⟩,rfl⟩
    exact htrans ((hread a ha u hu.1).mpr h) hu.2

theorem AbsorbsStrict.of_reflTransGen
    {Y : Type*} {C R : Y → Y → Prop} (h : ∀ ⦃a b⦄, R a b → AbsorbsStrict C a b)
    {a b : Y} (hp : Relation.ReflTransGen R a b) : AbsorbsStrict C a b := by
  induction hp with
  | refl => exact AbsorbsStrict.refl _ _
  | tail _ h' ih => exact ih.trans (h h')

end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput

variable (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside)

theorem actualCover_open_projection :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    IsOpenMap (fun y => (actualPathClassProjection x0 y).val) := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  let _ : PathConnectedSpace H.outside := H.actualExterior_pathConnected
  exact H.actualOutside_isOpen.isOpenEmbedding_subtypeVal.isOpenMap.comp
    (actualPathCoverProjection_isCoveringMap x0).isOpenMap

/-- A weak piece on the actual path space absorbs strict chronology
on either side. The covering endpoints and the lift of the weak piece
are kept fixed while perturbing each link. -/
theorem actualCover_piece_pushup :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    let p := actualPathClassProjection x0
    ∀ ⦃a b⦄, ActualCoverProjectedPiece H.g H.timeDirection H.outside p a b →
      AbsorbsStrict (ActualCoverProjectedChronological H.g H.timeDirection H.outside p) a b := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  dsimp only
  intro a b h
  obtain ⟨c,d,h0,h1,hd,he,hc,hv⟩ := h
  let p := actualPathClassProjection x0
  let P := fun y => (p y).val
  let V := H.timeDirection
  let C := ActualCoverProjectedChronological H.g V H.outside p
  have hcP : Continuous P := continuous_subtype_val.comp (actualPathCoverProjection_continuous x0)
  have htrans : ∀ ⦃x y z⦄, C x y → C y z → C x z := fun _ _ _ u v =>
    Relation.TransGen.trans u v
  choose W hW hWm hread using H.actualCover_strictLocalRead x0
  choose N hN hNm hpert using actual_local_pushup H.g H.g_smooth H.lorentz V
    H.direction_continuous H.timelike_direction
  let U := fun x => W x ∩ P ⁻¹' (N (P x))
  have hU : ∀ x, IsOpen (U x) := fun x => (hW x).inter ((hN (P x)).preimage hcP)
  have hUm : ∀ x, x ∈ U x := fun x => ⟨hWm x,hNm _⟩
  rw [← h0,← h1]
  apply actual_interval_local_to_global (AbsorbsStrict C) (AbsorbsStrict.refl C)
    (fun _ _ _ u v => u.trans v) U hU hUm d hd
  intro x i j hi hj hij hmap
  have hsub : Icc i j ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hi hj
  have hsub' : Ioo i j ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hi hj
  have hm : MapsTo c (Icc i j) (N (P x)) := by
    intro t ht
    rw [he (hsub ht)]
    exact (hmap ht).2
  have hp := hpert (P x) c i j hij hm (hc.mono hsub) (fun t ht => hv t (hsub' ht))
  rw [he (hsub (left_mem_Icc.mpr hij.le)),he (hsub (right_mem_Icc.mpr hij.le))] at hp
  exact AbsorbsStrict.local_open_image P (H.actualCover_open_projection x0) C
    (Chronological H.g V) (H.actualCover_chronological_open x0) htrans (hW x) (hread x)
    (hmap (left_mem_Icc.mpr hij.le)).1 (hmap (right_mem_Icc.mpr hij.le)).1 hp.1 hp.2

theorem actualCover_pushup :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    let p := actualPathClassProjection x0
    ∀ ⦃a b⦄, ActualCoverProjectedReach H.g H.timeDirection H.outside p a b →
      AbsorbsStrict (ActualCoverProjectedChronological H.g H.timeDirection H.outside p) a b := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  dsimp only
  intro a b h
  exact AbsorbsStrict.of_reflTransGen (H.actualCover_piece_pushup x0) h

/-- Every ordered subinterval of a lift between first-contact
spheres is achronal, with endpoints allowed to differ from the
minimizing pair. -/
theorem actualCover_first_subpath {R : ℝ} (hR : H.R < R) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    let p := actualPathClassProjection x0
    let J := ActualCoverProjectedReach H.g H.timeDirection H.outside p
    let C := ActualCoverProjectedChronological H.g H.timeDirection H.outside p
    ∀ (A B : Set (actualPathClassCover x0)), IsCompact A → IsCompact B → Disjoint A B →
    (∀ u ∈ A ∪ B, (p u).val ∈ H.selectedEnd.ι '' {v : SpaceModel | ‖v‖ = R}) →
    let F := H.actualCover_arrivals x0 A B
    F.Nonempty → ∀ a ∈ A, ∀ b ∈ B, ∀ x y, J a x → J y (H.actualCoverOrbitEval x0 (sInf F) b) →
      ¬C x y := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  dsimp only
  intro A B hA hB hd hS hF a ha b hb x y hax hyb hxy
  have h := (H.actualCover_first_arrival x0 hR A B hA hB hd hS hF).2.2 a ha b hb
  exact h ((H.actualCover_pushup x0 hyb).1 _ ((H.actualCover_pushup x0 hax).2 _ hxy))

end ClassificationInput
end EMClassification
#print axioms EMClassification.AbsorbsStrict.local_open_image
#print axioms EMClassification.AbsorbsStrict.of_reflTransGen
#print axioms EMClassification.ClassificationInput.actualCover_open_projection
#print axioms EMClassification.ClassificationInput.actualCover_piece_pushup
#print axioms EMClassification.ClassificationInput.actualCover_pushup
#print axioms EMClassification.ClassificationInput.actualCover_first_subpath
