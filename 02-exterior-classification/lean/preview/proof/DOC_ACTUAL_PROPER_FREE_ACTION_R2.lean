import CHRONOLOGY_ACTUAL_POINT_OPEN_COMBINED_R2
import DOC_ACTUAL_COMPACT_STATIONARY_ACTION_R2
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/- Original checked-digest draft block: CHRONOLOGY_ACTUAL_EXTERIOR_OPEN_FROM_POINT -/
open Set

namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- Point chronology openness reopens the original (unreplaced) DOC.
The underlying chronological relations here are the actual TimelikePiece
chains, and no quotient or end representative is changed. -/
theorem chronologyActualDOC_open_from_point
    (g : MetricField M) (V : (x : M) → TVec x)
    (φ : StationaryFlow M) (A : Set M)
    (hF : ∀ p, IsOpen {q | Chronological g V p q})
    (hP : ∀ q, IsOpen {p | Chronological g V p q}) :
    IsOpen (DOC g V φ A) := by
  have hp : chronoPast g V (saturation φ A) =
      ⋃ q : saturation φ A, {p | Chronological g V p q.val} := by
    apply Set.ext
    intro p
    rw [mem_iUnion]
    constructor
    · rintro ⟨q,hq,h⟩
      exact ⟨⟨q,hq⟩,h⟩
    · rintro ⟨q,h⟩
      exact ⟨q.val,q.property,h⟩
  have hf : chronoFuture g V (saturation φ A) =
      ⋃ p : saturation φ A, {q | Chronological g V p.val q} := by
    apply Set.ext
    intro q
    rw [mem_iUnion]
    constructor
    · rintro ⟨p,hp,h⟩
      exact ⟨⟨p,hp⟩,h⟩
    · rintro ⟨p,h⟩
      exact ⟨p.val,p.property,h⟩
  unfold DOC
  rw [hp,hf]
  exact (isOpen_iUnion fun (q : saturation φ A) => hP q.val).inter
    (isOpen_iUnion fun (p : saturation φ A) => hF p.val)

end EMClassification

/- Original checked-digest draft block: DOC_ACTUAL_ACTION_OPENNESS_DISCHARGE -/
open Set
open scoped Manifold

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualOutside_isOpen
    (H : ClassificationInput (M:=M) (S:=S)) : IsOpen H.outside :=
  chronologyActualDOC_open_from_point H.g H.timeDirection H.flow
    (endTail H.selectedEnd.ι H.R)
    (chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction)
    (chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction)

/-- The precise compact-preimage statement of properness for the original
stationary action on the original standard D∞, with the earlier local
chronology-openness inputs actually discharged. -/
theorem ClassificationInput.actualOrbitCompactPreimages
    (H : ClassificationInput (M:=M) (S:=S))
    (C : Set (H.outside × H.outside)) (hC : IsCompact C) :
    IsCompact ((fun u : ℝ × H.outside =>
      (u.2, stationaryRestriction H.flow H.outside H.outside_stationary u.1 u.2)) ⁻¹' C) :=
  H.actualOrbitCompactPreimages_of_chronoOpen
    (chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction)
    (chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz H.timeDirection
      H.direction_continuous H.timelike_direction)
    C hC

end EMClassification

/- Original checked-digest draft block: DOC_ACTUAL_PROPER_ACTION_MAP -/
open Set
open scoped Manifold

namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def ClassificationInput.actualOrbitActionMap (H : ClassificationInput (M:=M) (S:=S)) :
    ℝ × H.outside → H.outside × H.outside :=
  fun u => (u.2,stationaryRestriction H.flow H.outside H.outside_stationary u.1 u.2)

theorem ClassificationInput.actualOrbitActionMap_continuous
    (H : ClassificationInput (M:=M) (S:=S)) :
    Continuous H.actualOrbitActionMap := by
  have hst : Continuous (fun u : ℝ × H.outside =>
      stationaryRestriction H.flow H.outside H.outside_stationary u.1 u.2) := by
    apply Continuous.subtype_mk
    exact H.flow_smooth.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact continuous_snd.prodMk hst

/-- The original stationary action as a proper map, in the topology
inherited from the original D∞ on both sides. -/
theorem ClassificationInput.actualOrbitActionMap_proper
    (H : ClassificationInput (M:=M) (S:=S)) :
    IsProperMap H.actualOrbitActionMap := by
  let _ : T2Space M := H.hausdorff
  let _ : SecondCountableTopology M := H.secondCountable
  exact isProperMap_iff_isCompact_preimage.mpr
    ⟨H.actualOrbitActionMap_continuous, fun C hC => H.actualOrbitCompactPreimages C hC⟩

theorem ClassificationInput.actualOrbitActionMap_range
    (H : ClassificationInput (M:=M) (S:=S)) :
    range H.actualOrbitActionMap =
      {p : H.outside × H.outside | (orbitSetoid H.flow H.outside).r p.1 p.2} := by
  apply Set.ext
  intro p
  constructor
  · rintro ⟨⟨s,x⟩,rfl⟩
    exact ⟨s,rfl⟩
  · rintro ⟨s,hs⟩
    refine ⟨(s,p.1),Prod.ext rfl ?_⟩
    exact Subtype.ext hs

theorem ClassificationInput.actualOrbitRelation_closed
    (H : ClassificationInput (M:=M) (S:=S)) :
    IsClosed {p : H.outside × H.outside | (orbitSetoid H.flow H.outside).r p.1 p.2} := by
  rw [← H.actualOrbitActionMap_range]
  exact H.actualOrbitActionMap_proper.isClosedMap.isClosed_range

/-- Compactness controls the stabilizer of every actual exterior point,
including points at which the stationary vector is not assumed timelike. -/
theorem ClassificationInput.actualStationaryReturnTime_bounded
    (H : ClassificationInput (M:=M) (S:=S)) (p : H.outside) :
    ∃ R : ℝ, ∀ t : ℝ, H.flow.eval t p.val = p.val → |t| ≤ R := by
  let C : Set (H.outside × H.outside) := {(p,p)}
  have hC : IsCompact C := isCompact_singleton
  have hK : IsCompact (H.actualOrbitActionMap ⁻¹' C) :=
    H.actualOrbitActionMap_proper.isCompact_preimage hC
  have hP := (hK.image continuous_fst).image continuous_abs
  obtain ⟨R,hR⟩ := hP.bddAbove
  refine ⟨R,?_⟩
  intro t ht
  have hm : (t,p) ∈ H.actualOrbitActionMap ⁻¹' C := by
    change H.actualOrbitActionMap (t,p) = (p,p)
    exact Prod.ext rfl (Subtype.ext ht)
  exact hR ⟨t,⟨(t,p),hm,rfl⟩,rfl⟩

theorem ClassificationInput.actualStationaryAction_free
    (H : ClassificationInput (M:=M) (S:=S)) (p : H.outside) (t : ℝ)
    (ht : H.flow.eval t p.val = p.val) : t = 0 := by
  obtain ⟨R,hR⟩ := H.actualStationaryReturnTime_bounded p
  exact stationaryFree_of_bounded_returns H.flow p.val R hR t ht

end EMClassification

#print axioms EMClassification.chronologyActualDOC_open_from_point
#print axioms EMClassification.ClassificationInput.actualOutside_isOpen
#print axioms EMClassification.ClassificationInput.actualOrbitCompactPreimages
#print axioms EMClassification.ClassificationInput.actualOrbitActionMap
#print axioms EMClassification.ClassificationInput.actualOrbitActionMap_continuous
#print axioms EMClassification.ClassificationInput.actualOrbitActionMap_proper
#print axioms EMClassification.ClassificationInput.actualOrbitActionMap_range
#print axioms EMClassification.ClassificationInput.actualOrbitRelation_closed
#print axioms EMClassification.ClassificationInput.actualStationaryReturnTime_bounded
#print axioms EMClassification.ClassificationInput.actualStationaryAction_free
