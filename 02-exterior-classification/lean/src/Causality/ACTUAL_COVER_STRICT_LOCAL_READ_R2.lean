import CAUSAL_ACTUAL_COVER_STRICT_STATION_INVERSE
import DOC_ACTUAL_PATHCLASS_STATION_INVERSE
import DOC_ACTUAL_EXTERIOR_BASE_CHARTED

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Every point in the actual covering exterior has a single open
neighborhood on which strict reach is exactly base chronological reach.
Both endpoints are allowed to vary within this neighborhood. -/
theorem ClassificationInput.actualCover_strictLocalRead
    (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    ∀ b : actualPathClassCover x0, ∃ W : Set (actualPathClassCover x0),
    IsOpen W ∧ b ∈ W ∧ ∀ a ∈ W, ∀ y ∈ W,
      ActualCoverProjectedChronological H.g H.timeDirection H.outside
        (actualPathClassProjection x0) a y ↔
      Chronological H.g H.timeDirection (actualPathClassProjection x0 a).val
        (actualPathClassProjection x0 y).val := by
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  dsimp only
  intro b
  let p := actualPathClassProjection x0
  obtain ⟨U,hU,_⟩ := actualPathCoverChart_contains_small_center (p b) univ isOpen_univ (mem_univ _)
  have hb : p b ∈ U.site := hU ▸ U.center.property
  obtain ⟨N,hN,hbN,hNU,hconv⟩ := H.globally_hyperbolic.1 (p b) U.site U.isOpen_site hb
  have hπ : b ∈ p ⁻¹' U.site := hb
  rw [actualPathClassSheet_cover] at hπ
  obtain ⟨i,hi⟩ := mem_iUnion.mp hπ
  let S₀ := actualPathClassSheet x0 U.center.val U.site U.classLeg i
  have hS₀ : IsOpen S₀ := (actualPathCoverSheets_basis x0).isOpen ⟨U,i,rfl⟩
  let W := S₀ ∩ p ⁻¹' N
  have hW : IsOpen W := hS₀.inter (hN.preimage (actualPathCoverProjection_continuous x0))
  refine ⟨W,hW,⟨hi,hbN⟩,?_⟩
  intro a ha y hy
  refine ⟨actualCoverProjectedChronological_forget H.g H.timeDirection H.outside p,?_⟩
  intro h
  let A := saturation H.flow (endTail H.selectedEnd.ι H.R)
  let q := actualPathCoverStationInverse H.outside x0 U N hNU i
  have qr := actualPathCoverStationInverse_projection H.outside x0 U N hNU i
  have qc := actualPathCoverStationInverse_continuous H.outside x0 U N hNU i
  have ql := actualPathCoverStationInverse_left H.outside x0 U N hNU i
  have h' := actualCoverProjectedChronological_of_stationInverse H.g H.timeDirection A
    H.outside p N hconv q qc qr (a:=p a) (b:=p y) ha.2 hy.2 h
  have hqa := ql a ha.1 ⟨(p a).val,⟨p a,ha.2,rfl⟩⟩ rfl
  have hqy := ql y hy.1 ⟨(p y).val,⟨p y,hy.2,rfl⟩⟩ rfl
  exact Eq.mp (congrArg₂
    (ActualCoverProjectedChronological H.g H.timeDirection H.outside p) hqa hqy) h'

end EMClassification
#print axioms EMClassification.ClassificationInput.actualCover_strictLocalRead
