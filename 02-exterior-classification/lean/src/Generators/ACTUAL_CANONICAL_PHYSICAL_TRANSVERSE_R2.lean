import TOD6_HORIZON_GENERATOR_CANONICAL_NULL_NORMAL_COVARIANT
import TOD6_HORIZON_GENERATOR_ACTUAL_ORIGINAL_TRANSVERSE_PAST_NO_FRAME_R3

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The N used in the second original exponential is a physical
vector at the actual centre sheet, defined without a choice of chart. -/
def ClassificationInput.originalHorizonPhysicalTransverse
    (H : ClassificationInput (M:=M) (S:=S))
    (x : M) (k X Y V : TVec x) : TVec x :=
  horizonGeneratorNullNonorthogonal (H.g x) k X Y V

theorem ClassificationInput.original_horizon_physical_transverse_written
    (H : ClassificationInput (M:=M) (S:=S))
    (p x : M) (hx : x ∈ (extChartAt STModel p).source) (k X Y V : TVec x) :
    chartForward p x (H.originalHorizonPhysicalTransverse x k X Y V) =
      horizonGeneratorNullNonorthogonal (chartB (coordTensor H.g p) (extChartAt STModel p x))
        (chartForward p x k) (chartForward p x X) (chartForward p x Y) (chartForward p x V) := by
  refine (horizon_generator_null_nonorthogonal_covariant (H.g x) _
    (chartForward p x) k X Y V ?_).symm
  intro a b
  rw [chartB_read_at_source H.g p x hx]
  exact congrArg₂ (fun v w : TVec x => H.g x v w)
    (chartBackward_forward p x hx a) (chartBackward_forward p x hx b)

theorem ClassificationInput.original_horizon_physical_transverse_slots
    (H : ClassificationInput (M:=M) (S:=S))
    (x : M) (k X Y V : TVec x)
    (hk : H.g x k k = 0) (hX : H.g x k X = 0) (hY : H.g x k Y = 0)
    (hkV : H.g x k V ≠ 0) (hD : horizonScreenGramDet (H.g x) X Y ≠ 0)
    (hFuture : H.g x k (H.timeDirection x) < 0) :
    let N := H.originalHorizonPhysicalTransverse x k X Y V
    H.g x k N = 1 ∧ H.g x X N = 0 ∧ H.g x Y N = 0 ∧
      H.g x N N = 0 ∧ 0 < H.g x N (H.timeDirection x) := by
  dsimp only
  obtain ⟨hOne,hNX,hNY,hNull⟩ := horizon_generator_null_nonorthogonal_slots
    (H.g x) k X Y V (actualMetric_symmetry H.g H.lorentz x) hk hX hY hkV hD
  exact ⟨hOne,hNX,hNY,hNull,H.original_null_transverse_positive_time_pair
    x k (H.originalHorizonPhysicalTransverse x k X Y V) hk hFuture hNull hOne⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_horizon_physical_transverse_written
#print axioms EMClassification.ClassificationInput.original_horizon_physical_transverse_slots
