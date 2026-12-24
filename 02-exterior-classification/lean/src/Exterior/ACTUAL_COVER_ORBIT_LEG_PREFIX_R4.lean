import DOC_ACTUAL_COVER_ORBIT_ACTION_LAWS
import DOC_PATHCLASS_ACTUAL_PREFIX_LEGS
import Mathlib.Tactic.Ring

open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualCoverOrbitLeg_prefix
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside)
    (t : ℝ) (s : unitInterval) :
    ∃ e : H.actualCoverOrbitClock x ((s : ℝ) * t) = H.actualCoverOrbitLeg x t s,
      (H.actualCoverOrbitLeg x ((s : ℝ) * t)).cast rfl e.symm =
        actualPathPrefix (H.actualCoverOrbitLeg x t) s := by
  have he (u : ℝ) (r : unitInterval) :
      H.actualCoverOrbitLeg x u r = H.actualCoverOrbitClock x ((r : ℝ) * u) := by
    change H.actualCoverOrbitClock x (0+(u-0)*(r:ℝ)) = _
    rw [sub_zero,zero_add,mul_comm u]
  refine ⟨(he t s).symm,?_⟩
  apply DFunLike.ext
  intro r
  change H.actualCoverOrbitLeg x ((s : ℝ)*t) r =
    H.actualCoverOrbitLeg x t (actualUnitIntervalAffineLeg 0 s r)
  rw [he ((s : ℝ)*t) r, he t (actualUnitIntervalAffineLeg 0 s r)]
  congr 1
  change (r : ℝ)*((s : ℝ)*t) = ((1-(r:ℝ))*0+(r:ℝ)*(s:ℝ))*t
  ring

end EMClassification
#print axioms EMClassification.ClassificationInput.actualCoverOrbitLeg_prefix
