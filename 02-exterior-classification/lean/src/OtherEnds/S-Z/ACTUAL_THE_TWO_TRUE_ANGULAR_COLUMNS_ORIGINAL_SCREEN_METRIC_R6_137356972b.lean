import TOD6_OTHER_END_ACTUAL_THE_BARE_ORDINARY_PHYSICAL_HORIZON_POSSESSES_ONE_NATIVE_SCREEN_ROOM_WITH_FIXED_OPEN_ALL_ORDERS_SMOOTHNESS_TRUE_METRIC_ROWS_AND_THE_EXACT_SAME_GENERATOR_EQUIVALENCE_R6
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

theorem OriginalActualOrdinaryNullLeafRoom.the_same_physical_null_foliation_chart_reads_back_the_actual_manifold_derivative_of_each_of_its_four_native_columns
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (A:OriginalActualOrdinaryNullLeafRoom H p) (u:OriginalGeneratorTubeParameters):
    mfderiv STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) A.read p (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel A.toPhysical 0 u)=u:=by
  let I:=𝓘(ℝ,OriginalGeneratorTubeParameters)
  have a:MDifferentiableAt I STModel A.toPhysical 0:=A.to_regular.mdifferentiableAt (by decide)
  have b:MDifferentiableAt STModel I A.read p:=A.read_regular.mdifferentiableAt (by decide)
  have eq:A.read ∘ A.toPhysical=ᶠ[𝓝 (0:OriginalGeneratorTubeParameters)] id:=A.native_face.mono fun _ q=>q.1
  have r:mfderiv I I (A.read ∘ A.toPhysical) 0=ContinuousLinearMap.id ℝ OriginalGeneratorTubeParameters:=
    (eq.mfderiv_eq (I:=I) (I':=I)).trans (mfderiv_id (I:=I) (x:=(0:OriginalGeneratorTubeParameters)))
  have c:=mfderiv_comp_apply_of_eq (0:OriginalGeneratorTubeParameters) b a A.to_zero u
  exact c.symm.trans (congrArg (fun L:OriginalGeneratorTubeParameters→L[ℝ]OriginalGeneratorTubeParameters=>L u) r)

theorem OriginalNormalizedSmoothNullLeafRoom.the_original_metric_on_the_two_actual_source_columns_of_its_native_angular_screen_is_exactly_the_Euclidean_pairing
    {H:ClassificationInput (M:=M) (S:=S)} {p:M} (A:OriginalNormalizedSmoothNullLeafRoom H p) (u v:ℝ×ℝ):
    let T:=fun b:ℝ×ℝ=>mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel A.toPhysical 0 (0,(b,0))
    H.g p (T u) (T v)=u.1*v.1+u.2*v.2:=by
  let T:=fun b:ℝ×ℝ=>mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel A.toPhysical 0 (0,(b,0))
  have row(b:ℝ×ℝ):mfderiv STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) A.read p (T b)=(0,(b,0)):=
    A.toOriginalActualOrdinaryNullLeafRoom.the_same_physical_null_foliation_chart_reads_back_the_actual_manifold_derivative_of_each_of_its_four_native_columns _
  have U:(mfderiv STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) A.read p (T u)).2.2=0:=congrArg (fun z:OriginalGeneratorTubeParameters=>z.2.2) (row u)
  have V:(mfderiv STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) A.read p (T v)).2.2=0:=congrArg (fun z:OriginalGeneratorTubeParameters=>z.2.2) (row v)
  have h:=A.the_true_original_tangent_metric_is_the_Euclidean_bilinear_form_of_the_native_angular_manifold_read_on_the_kernel_of_the_same_true_transverse_height (T u) (T v) U V
  change H.g p (T u) (T v)=(mfderiv STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) A.read p (T u)).2.1.1*(mfderiv STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) A.read p (T v)).2.1.1 + (mfderiv STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) A.read p (T u)).2.1.2*(mfderiv STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) A.read p (T v)).2.1.2 at h
  rwa [row u,row v] at h
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.the_original_metric_on_the_two_actual_source_columns_of_its_native_angular_screen_is_exactly_the_Euclidean_pairing
