import RAY_ACTUAL_SPHERE_BOUNDARY
import DOC_ORIGINAL_ACTUAL_TAIL_R2
import DOC_STATIONARY_CLOCK_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
noncomputable section
variable (H : ClassificationInput (M:=M) (S:=S)) {R : ℝ}

theorem sphereAt_read (hR : H.R < R) (t : ℝ) (a : ActualEndUnitSphere) :
    (H.sphereAt hR t a).val = H.flow.eval t (H.selectedEnd.ι (R • a.val)) := by
  change H.flow.eval t (H.actualSphereChart hR a).val = _
  rw [H.actualSphereChart_val hR]

theorem sphereAt_chronological (hR : H.R < R) (a : ActualEndUnitSphere) {s t : ℝ} (hst : s < t) :
    Chronological H.g H.timeDirection (H.sphereAt hR s a).val (H.sphereAt hR t a).val := by
  let x := H.selectedEnd.ι (R • a.val)
  have hx : x ∈ endTail H.selectedEnd.ι H.R :=
    ⟨_, hR.trans_eq (H.actualSphereRadius_eq hR a).symm,rfl⟩
  rw [H.sphereAt_read hR,H.sphereAt_read hR]
  exact actualStationaryLine_chronological H.g H.timeDirection H.flow H.T
    H.complete_generator x (H.futureGeneratorOnOriginalTailOrbit hx) hst

theorem spherePast_nondecreasing (hR : H.R < R) : Monotone (H.spherePast hR) := by
  intro s t hst
  rcases hst.eq_or_lt with he | hlt
  · rw [he]
  rintro p ⟨q,⟨v,⟨a,rfl⟩,rfl⟩,hp⟩
  exact ⟨_,⟨H.sphereAt hR t a,mem_range_self a,rfl⟩,
    hp.trans (H.sphereAt_chronological hR a hlt)⟩

/-- The measured limiting past is exactly the original chronological
past of the selected stationary saturated end, not a new past set. -/
theorem spherePast_nat_exhaustion (hR : H.R < R) (a : ActualEndUnitSphere) :
    (⋃ n : ℕ, H.spherePast hR (n:ℝ)) = chronoPast H.g H.timeDirection H.saturatedEnd := by
  ext p
  constructor
  · intro hp
    obtain ⟨n,⟨q,⟨v,⟨b,rfl⟩,rfl⟩,hpq⟩⟩ := mem_iUnion.mp hp
    refine ⟨_,?_,hpq⟩
    rw [H.sphereAt_read hR]
    exact ⟨(n:ℝ),_,⟨_,hR.trans_eq (H.actualSphereRadius_eq hR b).symm,rfl⟩,rfl⟩
  · rintro ⟨q,hq,hpq⟩
    obtain ⟨t,ht⟩ := (H.actualOriginalTail_sandwich (R • a.val)
      (hR.trans_eq (H.actualSphereRadius_eq hR a).symm) q hq).2
    obtain ⟨n,hn⟩ := exists_nat_gt t
    rw [← H.sphereAt_read hR] at ht
    exact mem_iUnion.2 ⟨n,_,⟨H.sphereAt hR n a,mem_range_self a,rfl⟩,
      (hpq.trans ht).trans (H.sphereAt_chronological hR a hn)⟩

end
end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.sphereAt_chronological
#print axioms EMClassification.ClassificationInput.spherePast_nondecreasing
#print axioms EMClassification.ClassificationInput.spherePast_nat_exhaustion
