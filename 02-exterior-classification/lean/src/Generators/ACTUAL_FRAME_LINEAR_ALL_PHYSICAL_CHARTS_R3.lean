import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_LAW_RECHART_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_COVECTOR_WRITTEN_READ_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_ALL_REAL_FRAME_PHYSICAL_READER_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_FRAME_LINEAR_COEFFICIENT_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The linear true frame operator along an original physical curve,
written chart by chart but defined from one L and one covector. -/
def ClassificationInput.originalHorizonFrameOperator (H : ClassificationInput (M:=M) (S:=S))
    (β : ℝ → M) (L : (x : M) → TVec x) (lam : (x : M) → TVec x →L[ℝ] ℝ)
    (j : M) (t : ℝ) : SpaceTimeModel →L[ℝ] SpaceTimeModel :=
  horizonGeneratorFrameLinear (coordTensor H.g j)
    (horizonFrameWrittenGenerator L j) (horizonFrameWrittenCovector lam j)
    (extChartAt STModel j (β t))

theorem ClassificationInput.original_horizon_frame_linear_equation_all_charts
    (H : ClassificationInput (M:=M) (S:=S)) (β : ℝ → M) (hβ : Continuous β)
    (L : (x : M) → TVec x) (lam : (x : M) → TVec x →L[ℝ] ℝ)
    (c : ℝ → SpaceTimeModel) (t : ℝ) (p : M)
    (hp : β t ∈ (extChartAt STModel p).source) (hOne : lam (β t) (L (β t)) = 1)
    (hX : HasDerivAt ((extChartAt STModel p) ∘ β)
      (chartForward p (β t) (L (β t))) t)
    (hAux : ∀ j, β t ∈ (extChartAt STModel j).source →
      DifferentiableAt ℝ (horizonFrameWrittenCovector lam j) (extChartAt STModel j (β t)))
    (hFrame : HasDerivAt (fun r => chartForward p (β r) (c r))
      (H.originalHorizonFrameOperator β L lam p t (chartForward p (β t) (c t))) t) :
    HorizonFrameAt (fun j => β ⁻¹' (extChartAt STModel j).source)
      (originalHorizonFrameReader β) (fun p r v => H.originalHorizonFrameOperator β L lam p r v) c t := by
  intro j hj
  let x := (extChartAt STModel p) ∘ β
  let y := (extChartAt STModel j) ∘ β
  let E := fun s => chartForward p (β s) (c s)
  let E' := fun s => chartForward j (β s) (c s)
  let F := H.rechart p j
  let w := chartForward p (β t) (L (β t))
  let w' := chartForward j (β t) (L (β t))
  let G := coordTensor H.g p
  let G' := coordTensor H.g j
  let P := horizonFrameWrittenCovector lam p
  let P' := horizonFrameWrittenCovector lam j
  have hSources : ∀ᶠ s in 𝓝 t, β s ∈ (extChartAt STModel p).source ∧
      β s ∈ (extChartAt STModel j).source :=
    (hβ.continuousAt.eventually ((isOpen_extChartAt_source p).eventually_mem hp)).and
      (hβ.continuousAt.eventually ((isOpen_extChartAt_source j).eventually_mem hj))
  have hY : F (x t) = y t := H.rechart_val hp j
  have hW : fderiv ℝ F (x t) w = w' := H.rechart_deriv hp hj _
  have hGerm : E' =ᶠ[𝓝 t] (fun s => fderiv ℝ F (x s) (E s)) :=
    hSources.mono (fun s hs => (H.rechart_deriv hs.1 hs.2 _).symm)
  have hScalar : (fun s => P' (F (x s)) (fderiv ℝ F (x s) (E s))) =ᶠ[𝓝 t]
      (fun s => P (x s) (E s)) := by
    filter_upwards [hSources] with s hs
    change P' (H.rechart p j (extChartAt STModel p (β s)))
      (fderiv ℝ (H.rechart p j) (extChartAt STModel p (β s))
        (chartForward p (β s) (c s))) = P (extChartAt STModel p (β s)) (chartForward p (β s) (c s))
    rw [H.rechart_val hs.1 j,H.rechart_deriv hs.1 hs.2]
    exact (horizon_frame_written_covector_physical_read lam j (β s) hs.2 (c s)).trans
      (horizon_frame_written_covector_physical_read lam p (β s) hs.1 (c s)).symm
  have hP : P (x t) w = 1 :=
    (horizon_frame_written_covector_physical_read lam p (β t) hp _).trans hOne
  have hP' : P' (F (x t)) (fderiv ℝ F (x t) w) = 1 := by
    rw [hY,hW]
    exact (horizon_frame_written_covector_physical_read lam j (β t) hj _).trans hOne
  let d := H.originalHorizonFrameOperator β L lam p t (E t)
  have hFr : d + chartGamma G (x t) w (E t) =
      -(horizonGeneratorCovectorDerivative G P (x t) w (E t)) • w := by
    have hL : horizonFrameWrittenGenerator L p (x t) = w :=
      horizon_frame_written_generator_physical_read L p (β t) hp
    change horizonGeneratorFrameLinear G (horizonFrameWrittenGenerator L p) P (x t) (E t) +
      chartGamma G (x t) w (E t) = _
    rw [horizon_generator_frame_linear_reads]
    unfold horizonGeneratorFrameVelocity
    rw [hL,sub_add_cancel]
  obtain ⟨d',hD,hD'⟩ := horizon_actual_frame_law_rechart G G' P P' F x E t w d
    (H.rechart_iso hp hj).smooth (H.rechart_connection hp hj)
    (actualMetricConnectionAt H.g H.g_smooth H.lorentz p _ ((extChartAt STModel p).map_source hp))
    (hY.symm ▸ actualMetricConnectionAt H.g H.g_smooth H.lorentz j _ ((extChartAt STModel j).map_source hj))
    (hAux p hp) (hY.symm ▸ hAux j hj) hX hFrame hP hP' hFr hScalar
  have hVal : E' t = fderiv ℝ F (x t) (E t) := hGerm.self_of_nhds
  have hD₂ : d' = H.originalHorizonFrameOperator β L lam j t (E' t) := by
    have hL : horizonFrameWrittenGenerator L j (y t) = w' :=
      horizon_frame_written_generator_physical_read L j (β t) hj
    change d' + chartGamma G' (F (x t)) (fderiv ℝ F (x t) w)
        (fderiv ℝ F (x t) (E t)) =
      -(horizonGeneratorCovectorDerivative G' P' (F (x t)) (fderiv ℝ F (x t) w)
        (fderiv ℝ F (x t) (E t))) • fderiv ℝ F (x t) w at hD'
    rw [hY,hW,← hVal] at hD'
    change d' = horizonGeneratorFrameLinear G' (horizonFrameWrittenGenerator L j) P' (y t) (E' t)
    rw [horizon_generator_frame_linear_reads]
    unfold horizonGeneratorFrameVelocity
    rw [hL,← hD',add_sub_cancel_right]
  have hFin : HasDerivAt E' d' t := hD.congr_of_eventuallyEq hGerm
  rw [hD₂] at hFin
  exact hFin

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_horizon_frame_linear_equation_all_charts