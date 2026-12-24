import CAUSAL_ACTUAL_COVER_STRICT_LOCAL_READ_R2
import CAUSAL_ACTUAL_COVER_STRICT_SPLITS
import CHRONOLOGY_ACTUAL_POINT_OPEN_COMBINED_R2

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Openness with *both* lifted endpoints moving. Cut once near the
source and then once near the target of the remaining strict chain.
The connecting middle is unchanged; only the two short legs are
replaced, in their respective open sheets. -/
theorem ClassificationInput.actualCover_chronological_open
    (H : ClassificationInput (M:=M) (S:=S)) (x0 : H.outside) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    let p := actualPathClassProjection x0
    IsOpen {w : actualPathClassCover x0 × actualPathClassCover x0 |
      ActualCoverProjectedChronological H.g H.timeDirection H.outside p w.1 w.2} := by
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  let p := actualPathClassProjection x0
  let V := H.timeDirection
  let C := ActualCoverProjectedChronological H.g V H.outside p
  let P := fun y => (p y).val
  have hc : Continuous P := continuous_subtype_val.comp (actualPathCoverProjection_continuous x0)
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨u,b⟩ h
  change C u b at h
  obtain ⟨W,hW,hu,hWread⟩ := H.actualCover_strictLocalRead x0 u
  obtain ⟨Z,hZ,hb,hZread⟩ := H.actualCover_strictLocalRead x0 b
  obtain ⟨v,hv,huv,hvb⟩ := actualCoverProjectedChronological_split_initial
    H.g V H.outside p h W hW hu
  obtain ⟨a,ha,hva,hab⟩ := actualCoverProjectedChronological_split_terminal
    H.g V H.outside p hvb Z hZ hb
  let I := {x | Chronological H.g V x (P v)}
  let J := {x | Chronological H.g V (P a) x}
  have hI : IsOpen I := chronologyActualPoint_pastOpen H.g H.g_smooth H.lorentz
    V H.direction_continuous H.timelike_direction (P v)
  have hJ : IsOpen J := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz
    V H.direction_continuous H.timelike_direction (P a)
  have hlu : u ∈ W ∩ P ⁻¹' I := ⟨hu,(hWread u hu v hv).mp (Relation.TransGen.single huv)⟩
  have hrb : b ∈ Z ∩ P ⁻¹' J := ⟨hb,(hZread a ha b hb).mp (Relation.TransGen.single hab)⟩
  have hne := ((hW.inter (hI.preimage hc)).prod (hZ.inter (hJ.preimage hc))).mem_nhds
    (show (u,b) ∈ (W ∩ P ⁻¹' I) ×ˢ (Z ∩ P ⁻¹' J) from ⟨hlu,hrb⟩)
  apply Filter.mem_of_superset hne
  rintro ⟨x,y⟩ ⟨⟨hx,hxI⟩,⟨hy,hyJ⟩⟩
  have h1 := (hWread x hx v hv).mpr hxI
  have h2 := (hZread a ha y hy).mpr hyJ
  exact Relation.TransGen.trans (Relation.TransGen.trans h1 hva) h2

end EMClassification
#print axioms EMClassification.ClassificationInput.actualCover_chronological_open
