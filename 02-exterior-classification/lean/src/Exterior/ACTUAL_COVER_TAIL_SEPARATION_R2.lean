import DOC_ACTUAL_COVER_TAIL_SHEET

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside} {R : ℝ}
    {hR : H.R < R} {L L' : ActualEndUnitSphere → actualPathClassCover x0}

namespace TailSheet
variable (D : H.TailSheet x0 hR L)

theorem injective : Injective D.eval := by
  have hi : Injective (actualPathClassProjection x0 ∘ D.eval) := D.proj.symm ▸
    H.tailRun_embedding.injective
  exact fun _ _ h => hi (congrArg (actualPathClassProjection x0) h)

theorem openMap : IsOpenMap D.eval := by
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  exact actual_sheet_openMap (actualPathClassProjection x0)
    (actualPathCoverProjection_isLocalHomeomorph x0) D.eval D.cont
    (by rw [D.proj];exact H.tailRun_embedding.isOpenMap)

theorem embedding : Topology.IsOpenEmbedding D.eval :=
  Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨D.cont,D.injective,D.openMap⟩

def closedSide := D.eval '' {z : ℝ × H.FarLabel | R ≤ ‖z.2.val‖}
def openSide := D.eval '' {z : ℝ × H.FarLabel | R < ‖z.2.val‖}

theorem closed (hc : IsClosed (H.closedTube R)) : IsClosed D.closedSide := by
  let _ : T2Space M := H.hausdorff
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  let _ : T2Space (actualPathClassCover x0) := actualPathCover_t2 x0
  apply actual_sheet_closed (actualPathClassProjection x0) (actualPathCoverProjection_continuous x0)
    D.eval D.cont (by rw [D.proj];exact H.tailRun_embedding.isEmbedding)
  rw [D.proj]
  exact hc

theorem opened : IsOpen D.openSide :=
  D.openMap _ (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd).norm)

theorem side_sub : D.openSide ⊆ D.closedSide :=
  image_mono (fun z h => show R ≤ ‖z.2.val‖ from le_of_lt (show R < ‖z.2.val‖ from h))

theorem rim : ∀ z ∈ D.closedSide, z ∉ D.openSide →
    ∃ (t : ℝ) (a : ActualEndUnitSphere), H.actualCoverOrbitEval x0 t (L a) = z := by
  rintro _ ⟨⟨t,x⟩,hx,rfl⟩ h
  have hx' : ‖x.val‖ = R := le_antisymm
    (le_of_not_gt (fun hh => h ⟨(t,x),hh,rfl⟩)) hx
  have he : H.sphereLabel hR (H.tailDirection x) = x := by
    apply Subtype.ext
    change R • (H.tailDirection x).val = x.val
    rw [←hx',H.tailDirection_back]
  exact ⟨t,H.tailDirection x,(D.boundary t _).symm.trans
    (congrArg (fun y => D.eval (t,y)) he)⟩

theorem avoids_other (hsep : Disjoint (range L) (range L'))
    (hproj : actualPathClassProjection x0 ∘ L' = H.actualSphereChart hR)
    (a : ActualEndUnitSphere) (t : ℝ) :
    H.actualCoverOrbitEval x0 t (L' a) ∉ range D.eval := by
  rintro ⟨u,hu⟩
  have h : H.tailRun u = H.tailRun (t,H.sphereLabel hR a) := by
    rw [←congrFun D.proj u,comp_apply,hu,H.actualCoverOrbitEval_projection]
    exact congrArg (fun y => H.actualCoverOrbitClock y t) (congrFun hproj a)
  have he := H.tailRun_embedding.injective h
  subst u
  rw [D.boundary] at hu
  have eq := congrArg (H.actualCoverOrbitEval x0 (-t)) hu
  rw [← H.actualCoverOrbitEval_add,← H.actualCoverOrbitEval_add,neg_add_cancel,
    H.actualCoverOrbitEval_zero,H.actualCoverOrbitEval_zero] at eq
  exact disjoint_left.mp hsep (mem_range_self a) ⟨a,eq.symm⟩

end TailSheet

namespace ActualFirstConnector
variable (E : H.ActualFirstConnector x0 hR) {x : actualPathClassCover x0}

theorem outside_first (D : H.TailSheet x0 hR E.first)
    (hc : IsClosed (H.closedTube R))
    (h₁ : H.coverReach x0 E.start x) (h₂ : H.coverReach x0 x E.finish) (hne : x ≠ E.start) :
    x ∉ D.openSide := by
  refine E.avoids_first_interior (D.closed hc) D.opened D.side_sub D.rim ?_ h₁ h₂ hne
  exact fun h => D.avoids_other E.disjoint E.last_proj E.final E.time (image_subset_range _ _ h)

theorem outside_last (D : H.TailSheet x0 hR E.last)
    (hc : IsClosed (H.closedTube R))
    (h₁ : H.coverReach x0 E.start x) (h₂ : H.coverReach x0 x E.finish) (hne : x ≠ E.finish) :
    x ∉ D.openSide := by
  refine E.avoids_last_interior (D.closed hc) D.opened D.side_sub D.rim ?_ h₁ h₂ hne
  have he := D.avoids_other E.disjoint.symm E.first_proj E.initial 0
  rw [H.actualCoverOrbitEval_zero] at he
  exact fun h => he (image_subset_range _ _ h)

end ActualFirstConnector
end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.TailSheet.injective
#print axioms EMClassification.ClassificationInput.TailSheet.openMap
#print axioms EMClassification.ClassificationInput.TailSheet.embedding
#print axioms EMClassification.ClassificationInput.TailSheet.closed
#print axioms EMClassification.ClassificationInput.TailSheet.opened
#print axioms EMClassification.ClassificationInput.TailSheet.rim
#print axioms EMClassification.ClassificationInput.TailSheet.avoids_other
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.outside_first
#print axioms EMClassification.ClassificationInput.ActualFirstConnector.outside_last
