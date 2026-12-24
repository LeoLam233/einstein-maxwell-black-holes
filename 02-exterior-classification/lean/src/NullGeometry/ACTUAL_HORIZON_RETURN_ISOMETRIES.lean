import TOD6_HORIZON_EVENTUAL_ISOMETRY_SEQUENCE
import TOD6_ACTUAL_STATIONARY_FLIGHT
import DOC_ACTUAL_NULL_ENERGY_CORE_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The real stationary derivatives of returning points are
eventually genuine Lorentz linear equivalences in the original
chart. Early terms outside the chart impose no constraint. -/
theorem actual_horizon_return_chart_isometries (p : M) (τ : ℕ → ℝ)
    (hr : Tendsto (fun n => H.flow.eval (τ n) p) atTop (𝓝 p)) :
    let e := extChartAt STModel p
    ∃ L : ℕ → SpaceTimeModel ≃L[ℝ] SpaceTimeModel,
    ∀ᶠ n in atTop, (L n).toContinuousLinearMap = fderiv ℝ (H.stationWrite (τ n) p p) (e p) ∧
      ∀ a b, chartB (coordTensor H.g p) (e (H.flow.eval (τ n) p)) (L n a) (L n b) =
        chartB (coordTensor H.g p) (e p) a b := by
  dsimp only
  let e := extChartAt STModel p
  let z := e p
  let w := e.symm z
  let A := mfderiv STModel STModel e.symm z
  let G := chartB (coordTensor H.g p)
  let B := G z
  let C := fun n => G (e (H.flow.eval (τ n) p))
  let D := fun n => fderiv ℝ (H.stationWrite (τ n) p p) z
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hz : z ∈ e.target := e.map_source hp
  have hw : w ∈ e.source := e.map_target hz
  have he : e w = z := e.right_inv hz
  have hND (u : SpaceTimeModel) (hu : ∀ v, B u v = 0) : u = 0 := by
    have hK (v : TVec w) : H.g w v (A u) = 0 := by
      have hBack : A (chartForward p w v) = v := by
        rw [show A = mfderiv STModel STModel e.symm (e w) from by rw [he]]
        exact chartBackward_forward p w hw v
      have h := hu (chartForward p w v)
      change G z u (chartForward p w v) = 0 at h
      rw [chartB_physical,hBack] at h
      rw [actualMetric_symmetry H.g H.lorentz]
      exact h
    have h0 := actualLorentz_no_right_kernel H.g H.lorentz w (A u) hK
    have hi : chartForward p w (A u) = u := by
      rw [show A = mfderiv STModel STModel e.symm (e w) from by rw [he]]
      exact chartForward_backward p w hw u
    rw [h0,map_zero] at hi
    exact hi.symm
  have hM : ∀ᶠ n in atTop, ∀ a b, C n (D n a) (D n b) = B a b := by
    filter_upwards [hr.eventually ((isOpen_extChartAt_source p).mem_nhds hp)] with n hn a b
    have hSrc : H.flow.eval (τ n) (e.symm z) ∈ e.source := by
      change H.flow.eval (τ n) (e.symm (e p)) ∈ e.source
      rwa [e.left_inv hp]
    have h := H.stationWrite_metric (τ n) p p hz hSrc a b
    change G (e (H.flow.eval (τ n) (e.symm (e p)))) (D n a) (D n b) = _ at h
    rwa [e.left_inv hp] at h
  obtain ⟨L,hL⟩ := horizon_eventual_invertible_isometry_sequence B C D hND hM
  refine ⟨L,?_⟩
  filter_upwards [hL,hM] with n hEq hN
  refine ⟨hEq,fun a b => ?_⟩
  change C n ((L n).toContinuousLinearMap a) ((L n).toContinuousLinearMap b) = B a b
  rw [hEq]
  exact hN a b

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_horizon_return_chart_isometries

