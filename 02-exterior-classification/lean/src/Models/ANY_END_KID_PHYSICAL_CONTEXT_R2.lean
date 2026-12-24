import GEODESIC_ACTUAL_IMMERSION_KOSZUL_R6
import DOC_ACTUAL_TAIL_SWEEP_SLOTS_R2

/-! An arbitrary marked original AF end of the same physical problem.
This is a change of the spatial marking only: the original spacetime,
field, stationary T, time orientation, cut and constraints are not
replaced. In particular this context has no end timelikeness field. -/
namespace EMClassification
open Set Filter Function
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

structure OriginalKIDEndContext where
  raw:ClassificationInput (M:=M) (S:=S)
  selectedEnd:OriginalAsymptoticEnd raw.g raw.timeDirection raw.cut.inclusion
  R:ℝ
  beyond_original_radius:selectedEnd.R₀<R

def ClassificationInput.arbitraryOriginalKIDEnd (H:ClassificationInput (M:=M) (S:=S))
    (B:OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) :
    OriginalKIDEndContext (M:=M) (S:=S) :=
  ⟨H,B,B.R₀+1,by linarith only [show (0:ℝ)<1 from zero_lt_one]⟩

namespace OriginalKIDEndContext
variable (H:OriginalKIDEndContext (M:=M) (S:=S))

theorem tailCut_diff {u : SpaceModel} (hu:H.R<‖u‖) :
    MDifferentiableAt CutModel STModel H.selectedEnd.ι u := by
  have hopen : IsOpen {z : SpaceModel | H.selectedEnd.R₀<‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  exact (H.selectedEnd.smooth.contMDiffAt
    (hopen.mem_nhds (H.beyond_original_radius.trans hu))).mdifferentiableAt (by simp)

end OriginalKIDEndContext
end
end EMClassification
#print axioms EMClassification.ClassificationInput.arbitraryOriginalKIDEnd
#print axioms EMClassification.OriginalKIDEndContext.tailCut_diff
