import TOD4_GRAPH_ACTUAL_TILTED_NATIVE_SHAPE_PRODUCER

/-! The true induced first fundamental form bundled as a
continuous bilinear map at the same original spatial point.
The derivative is the ordinary derivative of this actual
same immersion's metric, not an auxiliary coefficient. -/
namespace EMClassification.Tod4
open Set Function Filter ContinuousLinearMap
open scoped Topology ContDiff BigOperators
noncomputable section

abbrev ActualGraphSpatialBilinear := SpaceModel→L[ℝ]SpaceModel→L[ℝ]ℝ

def actualGraphNativeInducedMetricCLM
    (G : Cov2) (j : SpaceModel→SpaceTimeModel) (x : SpaceModel) : ActualGraphSpatialBilinear :=
  let P : Ix3→SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ)
  ∑ i : Ix3,∑ k : Ix3,actualGraphImmersionNativeH G j x i k • (P i).smulRight (P k)

theorem actualGraph_native_induced_metricCLM_reads_true_immersion
    (G : Cov2) (j : SpaceModel→SpaceTimeModel) (x a b : SpaceModel) :
    actualGraphNativeInducedMetricCLM G j x a b=immersionMetric G j x a b := by
  unfold immersionMetric
  rw [←norm_cut_true_metric_all_slots G j (actualGraphImmersionNativeH G j) x a b (fun _ _=>rfl)]
  unfold actualGraphNativeInducedMetricCLM endMatrixPair
  simp only [_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  change (∑ i : Ix3,∑ k : Ix3,actualGraphImmersionNativeH G j x i k*(a i*b k))=
    ∑ i : Ix3,∑ k : Ix3,actualGraphImmersionNativeH G j x i k*a i*b k
  refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun k _=>?_))
  ring

theorem actualGraph_native_induced_metricCLM_differentiable
    (G : Cov2) (j : SpaceModel→SpaceTimeModel) (x : SpaceModel)
    (Q : MetricJetAt G (j x)) (J : ContDiffAt ℝ (1+1) j x) :
    DifferentiableAt ℝ (actualGraphNativeInducedMetricCLM G j) x := by
  let P : Ix3→SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ)
  have D (i k : Ix3) : DifferentiableAt ℝ (fun y=>actualGraphImmersionNativeH G j y i k) x :=
    immersionMetric_diff Q J (endUnitAxis i) (endUnitAxis k)
  change DifferentiableAt ℝ (fun y=>∑ i : Ix3,∑ k : Ix3,
    actualGraphImmersionNativeH G j y i k • (P i).smulRight (P k)) x
  exact DifferentiableAt.fun_sum (fun i _=>DifferentiableAt.fun_sum (fun k _=>
    actual_smul_slot_diff (D i k) ((P i).smulRight (P k))))

theorem actualGraph_native_induced_metricCLM_true_derivative
    (G : Cov2) (j : SpaceModel→SpaceTimeModel) (x d a b : SpaceModel)
    (Q : MetricJetAt G (j x)) (J : ContDiffAt ℝ (1+1) j x) :
    fderiv ℝ (actualGraphNativeInducedMetricCLM G j) x d a b=immersionDM G j x d a b := by
  let B := actualGraphNativeInducedMetricCLM G j
  let P := ContinuousLinearMap.apply ℝ (SpaceModel→L[ℝ]ℝ) a
  let R := ContinuousLinearMap.apply ℝ ℝ b
  have hB : HasFDerivAt B (fderiv ℝ B x) x :=
    (actualGraph_native_induced_metricCLM_differentiable G j x Q J).hasFDerivAt
  have h₁ : HasFDerivAt (P∘B) (P.comp (fderiv ℝ B x)) x :=
    P.hasFDerivAt.comp (f:=B) x hB
  have h : HasFDerivAt (fun y=>B y a b) (R.comp (P.comp (fderiv ℝ B x))) x :=
    R.hasFDerivAt.comp (f:=P∘B) x h₁
  have E := congrArg (fun S : SpaceModel→L[ℝ]ℝ=>S d) h.fderiv
  have R' : (fun y=>B y a b)=(fun y=>immersionMetric G j y a b) :=
    funext (fun y=>actualGraph_native_induced_metricCLM_reads_true_immersion G j y a b)
  rw [R'] at E
  change immersionDM G j x d a b=fderiv ℝ (actualGraphNativeInducedMetricCLM G j) x d a b at E
  exact E.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_native_induced_metricCLM_reads_true_immersion
#print axioms EMClassification.Tod4.actualGraph_native_induced_metricCLM_differentiable
#print axioms EMClassification.Tod4.actualGraph_native_induced_metricCLM_true_derivative