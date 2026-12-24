import NULL_AREA_OUTER_TUBE_AMBIENT_CLOSURE_R2
import RAY_ACTUAL_ATTAIN_AND_CROSS_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S)) (R : ℝ)

theorem closedTube_ambient_image_sat :
    Subtype.val '' H.closedTube R ⊆ H.saturatedEnd := by
  rintro _ ⟨_,⟨z,_,rfl⟩,rfl⟩
  rw [H.tailRun_val]
  exact ⟨z.1,_,⟨z.2.val,z.2.property,rfl⟩,rfl⟩

theorem closedTube_ambient_stationary (t : ℝ) :
    MapsTo (H.flow.eval t) (Subtype.val '' H.closedTube R) (Subtype.val '' H.closedTube R) := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  refine ⟨H.tailRun (t+z.1,z.2),⟨(t+z.1,z.2),hz,rfl⟩,?_⟩
  rw [H.tailRun_val,H.tailRun_val,H.flow.add]

/-- The region U in the original horizon argument is open. Its
external boundary is excluded using the margin all the way to the
ambient tube closure, not by silently treating the DOC as closed. -/
theorem rayRegion_isOpen_of_margin (hClosed : IsClosed (H.closedTube R))
    (hMargin : ∀ p ∈ closure (Subtype.val '' H.closedTube R), FutureTimelike H.g H.timeDirection p (H.T p)) :
    IsOpen (H.rayRegion R) := by
  let C : Set M := Subtype.val '' H.closedTube R
  let A := chronoFuture H.g H.timeDirection H.saturatedEnd
  have hA : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨q,hq,hqp⟩
    have hqOpen := chronologyActualPoint_futureOpen H.g H.g_smooth H.lorentz
      H.timeDirection H.direction_continuous H.timelike_direction q
    exact mem_of_superset (hqOpen.mem_nhds hqp) (fun x hx => ⟨q,hq,hx⟩)
  have he : A ∩ closure C = A ∩ C := by
    apply Subset.antisymm _ (inter_subset_inter_right A subset_closure)
    rintro p ⟨hpA,hpC⟩
    have hpD := H.actualStationaryTail_closure_inside
      (H.closedTube_ambient_image_sat R) (H.closedTube_ambient_stationary R) hMargin hpC hpA
    have hcl : (⟨p,hpD⟩ : H.outside) ∈ closure (H.closedTube R) := by
      rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      exact hpC
    rw [hClosed.closure_eq] at hcl
    exact ⟨hpA,⟨⟨p,hpD⟩,hcl,rfl⟩⟩
  have he' : H.rayRegion R = A ∩ (closure C)ᶜ := by
    change SDiff.sdiff A C = _
    ext p
    constructor
    · rintro ⟨ha,hc⟩
      exact ⟨ha,fun h => hc (show p ∈ A ∩ C from he ▸ ⟨ha,h⟩).2⟩
    · rintro ⟨ha,hc⟩
      exact ⟨ha,fun h => hc (subset_closure h)⟩
  rw [he']
  exact hA.inter isClosed_closure.isOpen_compl

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.closedTube_ambient_image_sat
#print axioms EMClassification.ClassificationInput.closedTube_ambient_stationary
#print axioms EMClassification.ClassificationInput.rayRegion_isOpen_of_margin
