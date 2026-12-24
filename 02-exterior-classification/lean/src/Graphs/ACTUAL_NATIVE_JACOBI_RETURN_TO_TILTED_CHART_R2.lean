import TOD4_GRAPH_ACTUAL_TRUE_NATIVE_H_K_RECHART
import TOD4_GRAPH_ACTUAL_SAME_NATIVE_NORMAL_JACOBI_R2

/-! The normal-chart Jacobi equation returns to the very same
un-normalized tilted graph. No division by its signed Killing
lapse, no normal phase change, and no second metric field. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.SwitchedFlux
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualGraph_native_laplacian_depends_on_same_metric_germ
    (h H : SpatialCov2) (f : SpaceModel→ℝ) (x : SpaceModel) (A : h=ᶠ[𝓝 x]H) :
    actualGraphNativeWrittenLaplacian h f x=actualGraphNativeWrittenLaplacian H f x := by
  let F := actualNativeSpatialVolumeCurrent h (actualGraphNativeWrittenGradient h f)
  let G := actualNativeSpatialVolumeCurrent H (actualGraphNativeWrittenGradient H f)
  have E (i : Ix3) : (fun y=>F y i)=ᶠ[𝓝 x](fun y=>G y i) := A.mono (fun y Y=>by
    simp only [F,G,actualNativeSpatialVolumeCurrent,actualGraphNativeWrittenGradient,actualHorizontalChartDensity,Y])
  have C : actualSpatialCoordinateDivergence F x=actualSpatialCoordinateDivergence G x := by
    unfold actualSpatialCoordinateDivergence
    apply Finset.sum_congr rfl
    intro i _
    unfold normCutSpatialPartial
    rw [(E i).fderiv_eq]
  change actualSpatialCoordinateDivergence F x/actualHorizontalChartDensity h x=
    actualSpatialCoordinateDivergence G x/actualHorizontalChartDensity H x
  rw [C]
  unfold actualHorizontalChartDensity
  rw [A.self_of_nhds]

theorem actualGraph_normal_chart_Jacobi_returns_to_same_tilted_graph
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (T : SpaceTimeModel→SpaceTimeModel)
    (F : SpaceModel→SpaceModel) (x : SpaceModel)
    (F₂ : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ 2 F y)
    (j₂ : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ 2 j (F y))
    (ortho : ∀ᶠ y in 𝓝 x,∀ a,chartB G (j (F y)) (n (F y)) (fderiv ℝ j (F y) a)=0)
    (nondeg : ∀ᶠ y in 𝓝 x,(actualSpatialJacobian F y).det≠0 ∧
      0<(actualGraphImmersionNativeH G j (F y)).det)
    (qD : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ (fun z=>-graphWrittenPair G j n (T∘j) z) (F y))
    (ud : ∀ i,DifferentiableAt ℝ (fun y=>actualNativeSpatialVolumeCurrent
      (actualGraphImmersionNativeH G j)
      (actualGraphNativeWrittenGradient (actualGraphImmersionNativeH G j)
        (fun z=>-graphWrittenPair G j n (T∘j) z)) y i) (F x))
    (normal : actualGraphNativeWrittenLaplacian (actualGraphImmersionNativeH G (j∘F))
      (fun z=>-graphWrittenPair G (j∘F) (n∘F) (T∘(j∘F)) z) x=
      (-chartB G ((j∘F) x) ((n∘F) x) (T ((j∘F) x)))*actualGraphRestrictedKillingPotential G (j∘F) (n∘F) x) :
    actualGraphNativeWrittenLaplacian (actualGraphImmersionNativeH G j)
      (fun z=>-graphWrittenPair G j n (T∘j) z) (F x)=
      (-chartB G (j (F x)) (n (F x)) (T (j (F x))))*actualGraphRestrictedKillingPotential G j n (F x) := by
  let h := actualGraphImmersionNativeH G j
  let H := actualGraphImmersionNativeH G (j∘F)
  let q := fun y=>-graphWrittenPair G j n (T∘j) y
  have diff : ∀ᶠ y in 𝓝 x,DifferentiableAt ℝ F y ∧ DifferentiableAt ℝ j (F y) :=
    (F₂.and j₂).mono (fun _ Y=>⟨Y.1.differentiableAt (by decide),Y.2.differentiableAt (by decide)⟩)
  have HH : H=ᶠ[𝓝 x]actualNativeSpatialMetricPull h F := by
    filter_upwards [F₂,j₂,ortho,(eventually_eventually_nhds.2 diff)] with y A B C D
    exact (actualGraph_true_induced_h_K_read_same_spatial_rechart G j n F y B A D C).1
  have E : actualGraphNativeWrittenLaplacian H (q∘F) x=actualGraphNativeWrittenLaplacian h q (F x) := by
    rw [actualGraph_native_laplacian_depends_on_same_metric_germ H _ (q∘F) x HH]
    exact actualGraph_same_native_laplacian_under_true_rechart h F q x F₂.self_of_nhds
      ((diff.and (qD.and nondeg)).mono (fun _ Y=>⟨Y.1.1,Y.2.1,Y.2.2⟩)) ud
  have P := (actualGraph_same_physical_maximal_trace_and_Jacobi_potential_rechart
    G j n F x j₂.self_of_nhds F₂.self_of_nhds diff ortho.self_of_nhds
    (isUnit_iff_ne_zero.mpr nondeg.self_of_nhds.2.ne')
    (isUnit_iff_ne_zero.mpr nondeg.self_of_nhds.1)).2
  change actualGraphNativeWrittenLaplacian H (q∘F) x=
    (-chartB G (j (F x)) (n (F x)) (T (j (F x))))*actualGraphRestrictedKillingPotential G (j∘F) (n∘F) x at normal
  rw [P,E] at normal
  exact normal

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_native_laplacian_depends_on_same_metric_germ
#print axioms EMClassification.Tod4.actualGraph_normal_chart_Jacobi_returns_to_same_tilted_graph
