import TOD6_OTHER_END_ACTUAL_FORWARD_LEVEL_ADMITTED_R2
import TOD6_OTHER_END_ACTUAL_CLOSED_RADIAL_TARGET_BOREL_R2
open Set Filter Function MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- Both the target and the covered subset are expressed in the same
original, possibly nonselected, marked asymptotic end. -/
theorem other_end_actual_forward_level_supplies_its_original_radial_target
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.outside)
    (origin : SpaceModel) (hOrigin : H.R < ‖origin‖) {R : ℝ}
    (hR : H.R < R) (hs : H.GoodSphere R) (a₀ : ActualEndUnitSphere)
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (r : ℝ) (hr : E.R₀ < r) (τ : ℝ) :
    let T := E.ι '' {x : SpaceModel | r ≤ ‖x‖}
    let A := {x : SpaceModel | r ≤ ‖x‖ ∧ ∃ p : H.outside, E.ι x = p.val ∧
      p.val ∈ H.rayRegion R ∧ H.otherEndActualForwardArrival (range (H.actualSphereChart hR)) p = τ}
    T ⊆ range H.cut.inclusion ∧ ∀ x ∈ A, E.R₀ < ‖x‖ ∧ E.ι x ∈ T ∧
      ∃ t a, H.admittedRay x₀ hR τ a t ∧ H.sphereRayEndpoint R τ (t,a) = E.ι x := by
  intro T A
  refine ⟨?_,?_⟩
  · rintro p ⟨x,hx,rfl⟩
    exact ⟨E.cutChart x,(E.sameCut (hr.trans_le hx)).symm⟩
  · rintro x ⟨hx,p,hp,hPR,hPT⟩
    obtain ⟨b,hAdm,hHit⟩ := H.other_end_forward_arrival_level_hits_original_admitted_endpoint
      x₀ origin hOrigin hR hs a₀ p τ hPR hPT
    exact ⟨hr.trans_le hx,⟨x,hx,rfl⟩,b.1,b.2,hAdm,hHit.trans hp.symm⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_forward_level_supplies_its_original_radial_target

