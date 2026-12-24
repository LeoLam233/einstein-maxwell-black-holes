import NULL_AREA_RAY_REGION_OPEN
import NULL_AREA_ACTUAL_PAIR_CONTINUITY_R3
import DOC_STATIONARY_TRUE_SWEEP_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Transfer the normalization margin on the initial geometric end to
all original stationary translates and their ambient limit points.
The original future sign follows from continuity plus Lorentzian
nonorthogonality rather than a second uniform asymptotic inequality. -/
theorem closedTube_closure_futureTimelike {R δ : ℝ}
    (hT : ContinuousDirection H.T) (hδ : 0 < δ)
    (hbound : ∀ X : SpaceModel, R ≤ ‖X‖ →
      H.g (H.selectedEnd.ι X) (H.T (H.selectedEnd.ι X)) (H.T (H.selectedEnd.ι X)) ≤ -δ) :
    ∀ p ∈ closure (Subtype.val '' H.closedTube R), FutureTimelike H.g H.timeDirection p (H.T p) := by
  let A : Set M := Subtype.val '' H.closedTube R
  have hQ := actualContinuousDirection_pair H.g H.g_smooth H.T H.T hT hT
  have hV := actualContinuousDirection_pair H.g H.g_smooth H.T H.timeDirection hT H.direction_continuous
  have hcopy (p : M) (hp : p ∈ A) :
      H.g p (H.T p) (H.T p) ≤ -δ ∧ H.g p (H.T p) (H.timeDirection p) ≤ 0 := by
    rcases hp with ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rw [H.tailRun_val]
    let x := H.selectedEnd.ι z.2.val
    have hφ : MDifferentiableAt STModel STModel (H.flow.eval z.1) x :=
      (H.metric_stationary z.1).1.contMDiffAt.mdifferentiableAt (by simp)
    have hpush := stationaryGenerator_pushforward H.flow H.T H.complete_generator z.1 x hφ
    have hR : R ≤ ‖z.2.val‖ := hz
    have hfar : x ∈ endTail H.selectedEnd.ι H.R := ⟨z.2.val,z.2.property,rfl⟩
    refine ⟨?_,(H.futureGeneratorOnOriginalTailOrbit hfar z.1).2.le⟩
    change H.g (H.flow.eval z.1 x) (H.T (H.flow.eval z.1 x)) (H.T (H.flow.eval z.1 x)) ≤ -δ
    rw [← hpush]
    exact (((H.metric_stationary z.1).2 x (H.T x) (H.T x)).symm.le).trans (hbound z.2.val hR)
  have hQc : closure A ⊆ {x | H.g x (H.T x) (H.T x) ≤ -δ} :=
    closure_minimal (fun x hx => (hcopy x hx).1) (isClosed_le hQ continuous_const)
  have hVc : closure A ⊆ {x | H.g x (H.T x) (H.timeDirection x) ≤ 0} :=
    closure_minimal (fun x hx => (hcopy x hx).2) (isClosed_le hV continuous_const)
  intro p hp
  have hq : H.g p (H.T p) (H.T p) < 0 := (hQc hp).trans_lt (neg_lt_zero.mpr hδ)
  exact ⟨hq,lt_of_le_of_ne (hVc hp)
    (actualTimelike_pair_ne_zero H.g H.lorentz p (H.T p) (H.timeDirection p) hq (H.timelike_direction p))⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.closedTube_closure_futureTimelike
