import TOD6_HORIZON_GENERATOR_ACTUAL_WRITTEN_FRAME_BUNDLE_COMPACT_R2
import TOD6_HORIZON_ACTUAL_FUTURE_CAUSAL_NULL_PERP_POSITIVE_LINE_R2

open Set Filter Function
open scoped Topology Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The screen for an incoming original normal tip is obtained
from the actual Lorentz form in its own chart. It is not a
geometric hypothesis on the rough cut or the limiting curve. -/
theorem ClassificationInput.actual_written_future_null_orthogonal_line
    (H : ClassificationInput (M:=M) (S:=S)) (p : M) (y : SpaceTimeModel)
    (hy : y ∈ (extChartAt STModel p).target)
    (k w : SpaceTimeModel)
    (hK : chartB (coordTensor H.g p) y k k = 0)
    (hW : chartB (coordTensor H.g p) y w w ≤ 0)
    (hOr : chartB (coordTensor H.g p) y k w = 0)
    (hTk : chartB (coordTensor H.g p) y k (writtenTime H.timeDirection p y) < 0)
    (hTw : chartB (coordTensor H.g p) y w (writtenTime H.timeDirection p y) < 0) :
    ∃ a : ℝ, 0 < a ∧ w = a • k := by
  let J := ContinuousLinearEquiv.refl ℝ SpaceTimeModel
  let B := chartB (coordTensor H.g p) y
  have hy' : 0 + J y ∈ (extChartAt STModel p).target := by
    simpa only [J,ContinuousLinearEquiv.refl_apply,zero_add] using hy
  obtain ⟨E,hE⟩ := horizon_actual_affine_written_Lorentz_frame H.g H.lorentz p 0 y J hy'
  have hB (u v : SpaceTimeModel) : B u v = -((E u) 0 * (E v) 0) +
      ∑ i : Fin 3, (E u) i.succ * (E v) i.succ := by
    have he := hE u v
    change chartB (nullFluxBoxMetric (coordTensor H.g p) 0 J) y u v = _ at he
    rw [nullFluxBoxMetric_bilinear] at he
    simpa only [B,J,ContinuousLinearEquiv.refl_apply,zero_add] using he
  obtain ⟨X,Y,hS⟩ := horizon_lightScreen_from_written_Lorentz_frame B E hB k
  have hSym := chartB_symm H.g H.lorentz p y
  obtain ⟨N,hN,hNX,hNY⟩ := hS.transverse hSym hTk.ne
  exact hS.future_causal_null_perp_positive_line hSym hK hN hNX hNY hOr hW hTk hTw

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_written_future_null_orthogonal_line
