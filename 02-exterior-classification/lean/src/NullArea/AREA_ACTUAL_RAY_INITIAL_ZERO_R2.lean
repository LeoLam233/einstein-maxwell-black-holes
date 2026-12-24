import NULL_AREA_ACTUAL_PAST_EXHAUSTION
import RAY_ACTUAL_SPHERE_COVERAGE
import RAY_ACTUAL_FLIGHT_REFL

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S)) {R : ℝ}

theorem actualSphere_rayStart_read (hR : H.R < R) (t : ℝ) (a : ActualEndUnitSphere) :
    H.sphereRayEndpoint R t (0,a) = (H.sphereAt hR t a).val := by
  have he := pastPhase_eq (a:=((0:ℝ),H.sphereState t R a)) (Flight.refl H (H.sphereState t R a))
  change (H.pastPhase ((0:ℝ),H.sphereState t R a)).1 = _
  rw [he,H.sphereAt_read hR]
  rfl

theorem actualSphere_start_mem_tube (hR : H.R < R) (t : ℝ) (a : ActualEndUnitSphere) :
    (H.sphereAt hR t a).val ∈ Subtype.val '' H.closedTube R := by
  have ha := H.actualSphereRadius_eq hR a
  let z : ℝ × H.FarLabel := (t,⟨R • a.val,hR.trans_eq ha.symm⟩)
  exact ⟨H.tailRun z,⟨z,ha.ge,rfl⟩,(H.tailRun_val z).trans (H.sphereAt_read hR t a).symm⟩

/-- The compactly supported test on U vanishes at the actual
starting sphere, paying the initial boundary term in every
truncated-ray integration by parts. -/
theorem actualRayStart_test_zero (hR : H.R < R) (t : ℝ) (a : ActualEndUnitSphere)
    (φ : M → ℝ) (hφ : support φ ⊆ H.rayRegion R) :
    φ (H.sphereRayEndpoint R t (0,a)) = 0 := by
  rw [H.actualSphere_rayStart_read hR]
  by_contra hh
  exact (hφ hh).2 (H.actualSphere_start_mem_tube hR t a)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualSphere_rayStart_read
#print axioms EMClassification.ClassificationInput.actualSphere_start_mem_tube
#print axioms EMClassification.ClassificationInput.actualRayStart_test_zero
