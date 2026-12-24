import DOC_ACTUAL_COVER_ORBIT_ACTION_FORMULA
import Mathlib.Tactic.Ring

open Set
open scoped Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The original lifted stationary composition law at the path-class
level. The endpoint identity is the real signed-time group law; the
homotopy moves only the real clock along the existing orbit. -/
theorem ClassificationInput.actualCoverOrbitLeg_add_homotopic
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (s t : ℝ) :
    (((H.actualCoverOrbitLeg x t).trans
      (H.actualCoverOrbitLeg (H.actualCoverOrbitClock x t) s)).cast rfl
        (H.actualCoverOrbitClock_add x s t)).Homotopic
      (H.actualCoverOrbitLeg x (s+t)) := by
  let f := H.actualCoverOrbitClock x
  let r := ((actualCoverClockLeg 0 t).map f.continuous)
  let v := ((actualCoverClockLeg t (s+t)).map f.continuous)
  have hv : (H.actualCoverOrbitLeg (f t) s).cast rfl
      (H.actualCoverOrbitClock_add x s t) = v := by
    ext z
    apply congrArg (fun y : H.outside => y.val)
    change H.actualCoverOrbitClock (f t) (0 + (s-0) * (z : ℝ)) =
      H.actualCoverOrbitClock x (t + ((s+t)-t) * (z : ℝ))
    rw [← H.actualCoverOrbitClock_add]
    congr 1
    ring
  have he :
      (((H.actualCoverOrbitLeg x t).trans
        (H.actualCoverOrbitLeg (f t) s)).cast rfl
          (H.actualCoverOrbitClock_add x s t)) =
      (r.trans v).cast (H.actualCoverOrbitClock_zero x).symm rfl := by
    rw [Path.cast_trans _ _ rfl rfl _,Path.cast_rfl_rfl,hv,
      Path.cast_trans r v _ rfl rfl,Path.cast_rfl_rfl]
    rfl
  rw [he]
  exact (H.actualCoverOrbitClock_trans_homotopic x 0 t (s+t)).pathCast
    (H.actualCoverOrbitClock_zero x).symm rfl

end EMClassification

#print axioms EMClassification.ClassificationInput.actualCoverOrbitLeg_add_homotopic
