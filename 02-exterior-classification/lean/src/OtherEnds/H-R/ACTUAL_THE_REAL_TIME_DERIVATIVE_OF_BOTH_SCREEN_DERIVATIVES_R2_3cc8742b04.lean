import TOD6_OTHER_END_ACTUAL_THE_TRUE_SPATIAL_DIFFERENTIAL_OF_EVERY_ADMITTED_ORIGINAL_LINEAR_SCREEN_DISK_IS_THE_NATIVE_JACOBIAN_OF_THE_ACTUAL_GEODESIC_FLOW_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Formula for the actual clock column at any admitted launch. It
uses the physical manifold derivative of the same exp, and the true time
derivatives of the written incoming frame. -/
theorem ClassificationInput.other_end_actual_native_longitudinal_screen_column_is_the_true_geodesic_phase_jacobian_of_its_incoming_clock_and_native_frame_jets
    (H:ClassificationInput (M:=M) (S:=S)) (β:ℝ→M) (s:ℝ) (p:M) (hp:β s∈(extChartAt STModel p).source)
    (hβ:ContinuousAt β s) (U V:(t:ℝ)→TVec (β t)) (a b:ℝ) (v u w:SpaceTimeModel)
    (hx:HasDerivAt (fun t:ℝ => (extChartAt STModel p) (β t)) v s)
    (hU:HasDerivAt (fun t:ℝ => chartForward p (β t) (U t)) u s)
    (hV:HasDerivAt (fun t:ℝ => chartForward p (β t) (V t)) w s)
    {o:SpaceTimeModel} (A:ActualChartIVP (coordTensor H.g p) (extChartAt STModel p).target o)
    (hA:phaseIn p (β s,a • U s+b • V s)∈A.domain) :
    let F:=fun t:ℝ => H.actualExpBase (β t,a • U t+b • V t)
    MDifferentiableAt RModel STModel F s ∧
      chartForward p (F s) (mfderiv RModel STModel F s (1:ℝ))=
        fderiv ℝ A.exp (phaseIn p (β s,a • U s+b • V s)) (v,a • u+b • w) := by
  dsimp only
  let e:=extChartAt STModel p
  let dir:=fun t:ℝ => a • U t+b • V t
  let F:=fun t:ℝ => H.actualExpBase (β t,dir t)
  let j:=fun t:ℝ => chartForward p (β t) (dir t)
  let χ:=fun t:ℝ => phaseIn p (β t,dir t)
  have hh : HasDerivAt (fun t:ℝ => a • chartForward p (β t) (U t)+b • chartForward p (β t) (V t)) (a • u+b • w) s :=
    (hU.const_smul a).add (hV.const_smul b)
  have hd : HasDerivAt j (a • u+b • w) s := by
    apply hh.congr_of_eventuallyEq
    filter_upwards [] with t
    change chartForward p (β t) (a • U t+b • V t)=_
    rw [(chartForward p (β t)).map_add,(chartForward p (β t)).map_smul,(chartForward p (β t)).map_smul]
  have hχ:HasDerivAt χ (v,a • u+b • w) s:=hx.prodMk hd
  have hG:=H.other_end_actual_native_exp_has_one_exact_written_germ_over_any_moving_admitted_physical_phase
    β dir s p hp hβ hd.continuousAt A hA
  have hexp : HasFDerivAt A.exp (fderiv ℝ A.exp (χ s)) (χ s) := ((A.joint_regular hA).snd.differentiableAt (by norm_num)).hasFDerivAt
  have hW : HasDerivAt (e ∘ F) (fderiv ℝ A.exp (χ s) (v,a • u+b • w)) s :=
    (hexp.comp_hasDerivAt s hχ).congr_of_eventuallyEq (hG.mono (fun _ h => h.2))
  obtain ⟨hM,hJ⟩:=other_end_actual_true_chart_target_germ_and_written_first_derivative_determine_the_physical_mfderivative
    F s p _ (hG.mono (fun _ h => h.1)) hW.hasFDerivAt
  exact ⟨hM,by simpa only [ContinuousLinearMap.toSpanSingleton_apply,one_smul] using hJ (1:ℝ)⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_longitudinal_screen_column_is_the_true_geodesic_phase_jacobian_of_its_incoming_clock_and_native_frame_jets
