import DOC_ACTUAL_FIXED_END_CYLINDER_R2
import DOC_ACTUAL_ORIGINAL_ORBIT_TOPOLOGY_R2

open Set Topology
open scoped Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A relatively closed set in the original cut has closed image in the
original stationary orbit space. Compactness of the cut set is not needed. -/
theorem ClassificationInput.actualCutClosedSet_closedOrbitImage
    (H : ClassificationInput (M:=M) (S:=S))
    (x : SpaceModel) (hx : H.R < ‖x‖)
    (A : Set H.outside) (hA : IsClosed A) (hcut : A ⊆ H.cutInExterior) :
    IsClosed (Quotient.mk (orbitSetoid H.flow H.outside) '' A) := by
  let π := Quotient.mk (orbitSetoid H.flow H.outside)
  let φ := stationaryRestriction H.flow H.outside H.outside_stationary
  let T : Set H.outside := {z | ∃ t : ℝ, ∃ y ∈ A, φ t y = z}
  have hT : IsClosed T := H.actualStationaryTube_closed_of_fixedEndBracket x hx A hA hcut
  have he : π ⁻¹' (π '' A) = T := by
    ext z
    constructor
    · rintro ⟨y,hy,hz⟩
      obtain ⟨t,ht⟩ := Quotient.exact hz
      exact ⟨t,y,hy,Subtype.ext ht⟩
    · rintro ⟨t,y,hy,hz⟩
      exact ⟨y,hy,Quotient.sound ⟨t,congrArg Subtype.val hz⟩⟩
  change IsClosed (π '' A)
  apply isOpen_compl_iff.mp
  apply H.actualOutsideOrbitOpenProjection.isQuotientMap.isOpen_preimage.mp
  change IsOpen ((π ⁻¹' (π '' A))ᶜ)
  rw [he]
  exact hT.isOpen_compl

end EMClassification

#print axioms EMClassification.ClassificationInput.actualCutClosedSet_closedOrbitImage
