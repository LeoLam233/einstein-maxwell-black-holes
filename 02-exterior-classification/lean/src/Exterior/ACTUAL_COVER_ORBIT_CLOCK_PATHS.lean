import DOC_ACTUAL_PROPER_FREE_ACTION_R2
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open Set
open scoped Manifold
namespace EMClassification

/-- The affine clock path is defined for signed and unordered real
endpoints. In particular the lifted stationarity law is not restricted
to future-directed times. -/
def actualCoverClockLeg (s t : ℝ) : Path s t where
  toFun u := s + (t-s) * (u : ℝ)
  continuous_toFun := continuous_const.add (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by simp

theorem actualCoverClockLeg_trans_homotopic (r s t : ℝ) :
    ((actualCoverClockLeg r s).trans (actualCoverClockLeg s t)).Homotopic
      (actualCoverClockLeg r t) := by
  exact SimplyConnectedSpace.paths_homotopic _ _

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def ClassificationInput.actualCoverOrbitClock
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) :
    C(ℝ,H.outside) :=
  ⟨fun t => stationaryRestriction H.flow H.outside H.outside_stationary t x,
    continuous_snd.comp (H.actualOrbitActionMap_continuous.comp
      (continuous_id.prodMk continuous_const))⟩

/-- The signed-clock concatenation remains homotopic after mapping
through the actual restricted stationary orbit, not a new flow. -/
theorem ClassificationInput.actualCoverOrbitClock_trans_homotopic
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.outside) (r s t : ℝ) :
    (((actualCoverClockLeg r s).map (H.actualCoverOrbitClock x).continuous).trans
      ((actualCoverClockLeg s t).map (H.actualCoverOrbitClock x).continuous)).Homotopic
      ((actualCoverClockLeg r t).map (H.actualCoverOrbitClock x).continuous) := by
  rw [← Path.map_trans]
  exact (actualCoverClockLeg_trans_homotopic r s t).map (H.actualCoverOrbitClock x)

end EMClassification

#print axioms EMClassification.actualCoverClockLeg_trans_homotopic
#print axioms EMClassification.ClassificationInput.actualCoverOrbitClock_trans_homotopic
