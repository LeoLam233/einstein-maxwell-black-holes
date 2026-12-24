import TOD6_OTHER_END_ACTUAL_IN_ANY_GENUINE_ORIGINAL_CHART_ROOM_THE_ACTUAL_PULLBACK_METRIC_ON_TWO_TUBE_COLUMNS_EQUALS_THE_SAME_INTRINSIC_SPACETIME_METRIC_ON_THE_TWO_PHYSICAL_MANIFOLD_DERIVATIVES
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.a_true_nonzero_written_null_curve_in_a_genuine_spacetime_chart_reads_back_as_a_physical_null_curve_with_its_exact_original_manifold_velocity
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (C:ℝ→SpaceTimeModel) (s:ℝ) (v:SpaceTimeModel)
    (target:C s∈(extChartAt STModel p).target) (jet:HasDerivAt C v s) (nz:v≠0) (null:chartB (coordTensor H.g p) (C s) v v=0):
    let F:ℝ→M:=(extChartAt STModel p).symm ∘ C
    MDifferentiableAt RModel STModel F s ∧ chartForward p (F s) (velocity F s)=v ∧
      velocity F s≠0 ∧ H.g (F s) (velocity F s) (velocity F s)=0:=by
  let e:=extChartAt STModel p
  let F:=e.symm ∘ C
  have win:∀ᶠ t in 𝓝 s,C t∈e.target:=jet.continuousAt.eventually ((isOpen_extChartAt_target p).mem_nhds target)
  have source:∀ᶠ t in 𝓝 s,F t∈e.source:=win.mono (fun t ht=>e.map_target ht)
  have eq:(e ∘ F)=ᶠ[𝓝 s] C:=win.mono (fun t ht=>e.right_inv ht)
  have cw:DifferentiableAt ℝ (e ∘ F) s:=jet.differentiableAt.congr_of_eventuallyEq eq
  obtain ⟨md,g⟩:=H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives p F s 1 1 source cw
  have col:fderiv ℝ (e ∘ F) s (1:ℝ)=v:=by
    rw [eq.fderiv_eq,jet.hasFDerivAt.fderiv]
    simp
  have ed:MDifferentiableAt STModel STModel e (F s):=mdifferentiableAt_extChartAt (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using source.self_of_nhds)
  have read:chartForward p (F s) (velocity F s)=v:=by
    rw [←col,←mfderiv_eq_fderiv,mfderiv_comp s ed md]
    rfl
  have non:velocity F s≠0:=by intro zero;rw [zero,map_zero] at read;exact nz read.symm
  have qc:e (F s)=C s:=eq.self_of_nhds
  change chartB (coordTensor H.g p) (e (F s)) (fderiv ℝ (e ∘ F) s 1) (fderiv ℝ (e ∘ F) s 1)=H.g (F s) (velocity F s) (velocity F s) at g
  rw [qc,col] at g
  exact ⟨md,read,non,g.symm.trans null⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.a_true_nonzero_written_null_curve_in_a_genuine_spacetime_chart_reads_back_as_a_physical_null_curve_with_its_exact_original_manifold_velocity
