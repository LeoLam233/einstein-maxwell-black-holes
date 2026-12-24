
import TOD2_REALIZATION_ACTUAL_CARTESIAN_DUAL_SAME_AMBIENT_CHART_R8
import TOD2_REALIZATION_ACTUAL_EUCLIDEAN_OPEN_SUBTYPE_COLUMNS_R3

/-! A true same-field pullback through an invertible tangent map
has the native Lorentz determinant sign in the very same matrix. -/
namespace EMClassification.ConverseGlue
open Set Function Topology TopologicalSpace Tod4
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1770000
local notation "E" => SpaceTimeModel

theorem original_actual_native_metric_matrix_negative_det
    {M:Type*} [TopologicalSpace M] [ChartedSpace E M]
    (g:MetricField M) (L:LorentzSignature g) (p:M)
    (A:Cov2) (z:E) (J:E≃L[ℝ]E)
    (H:∀u v:E,g p (J u) (J v)=chartB A z u v) :
    (A z).det<0 := by
  let U:Opens E:=⊤
  let x:U:=⟨z,trivial⟩
  let G:MetricField U:=fun _=>
    ((ContinuousLinearMap.compL ℝ E E ℝ).flip J.toContinuousLinearMap).comp
      ((g p).comp J.toContinuousLinearMap)
  have q (w:U) (u v:E) : G w u v=g p (J u) (J v):=rfl
  have hLor : LorentzSignature G:=by
    intro w
    obtain ⟨K,P⟩:=L p
    exact ⟨J.trans K,fun u v=>(q w u v).trans (P (J u) (J v))⟩
  have x₀:extChartAt STModel x x=z:=
    actual_euclidean_open_subtype_forward_reads_the_original_value U x x
  have Z:z∈(extChartAt STModel x).target:=x₀ ▸ mem_extChartAt_target x
  have A₀:coordTensor G x z=A z:=by
    ext i j
    let w:U:=(extChartAt STModel x).symm z
    have D (v:E):(mfderiv STModel STModel (extChartAt STModel x).symm z v:E)=v:=
      (actual_euclidean_open_subtype_inverse_reads_exact_value_and_tangent_columns U x z Z v).2
    change G w (mfderiv STModel STModel (extChartAt STModel x).symm z (eAxis i))
      (mfderiv STModel STModel (extChartAt STModel x).symm z (eAxis j))=_
    simp only [D,q,H,chartB_axes]
  rw [←A₀]
  exact actualWritten_lorentz_det_negative G hLor x Z

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.original_actual_native_metric_matrix_negative_det
