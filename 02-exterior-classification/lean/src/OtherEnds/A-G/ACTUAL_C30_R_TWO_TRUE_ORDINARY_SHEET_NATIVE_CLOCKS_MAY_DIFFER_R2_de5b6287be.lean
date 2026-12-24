import TOD6_OTHER_END_ACTUAL_C30R_A_SMOOTH_MAP_INTO_THE_NATIVE_ORDINARY_SHEET_PULLS_BACK_THE_ORIGINAL_METRIC_BY_ITS_ACTUAL_ANGULAR_READER_ONLY_WITHOUT_ANY_EQUALITY_OF_CLOCKS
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

theorem OriginalNormalizedSmoothNullLeafRoom.two_actual_maps_into_the_same_true_ordinary_horizon_with_the_same_angular_germ_have_identical_physical_pullback_forms_even_when_their_original_spacetime_events_differ
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p)(ord:p∈H.Hplus)
    {X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X]:
    let I:=𝓘(ℝ,ℝ×ℝ);let R:=fun z:M=>(A.read z).2.1
    ∃O:Set M,IsOpen O ∧ p∈O ∧ ∀(f g:X→M)(x:X),f x∈O→g x∈O→
      MDifferentiableAt I STModel f x→MDifferentiableAt I STModel g x→
      (∀ᶠ y in 𝓝 x,f y∈H.HplusClosed ∧ g y∈H.HplusClosed)→
      (R∘f)=ᶠ[𝓝 x](R∘g)→∀u v:TangentSpace I x,
         H.g (f x) (mfderiv I STModel f x u) (mfderiv I STModel f x v)=
         H.g (g x) (mfderiv I STModel g x u) (mfderiv I STModel g x v):=by
  intro I R
  have pay:=A.the_original_physical_metric_of_any_smooth_map_tangent_to_the_true_ordinary_sheet_is_exactly_the_pullback_of_its_actual_angular_metric_through_the_same_native_reader (X:=X) ord
  obtain ⟨O,sub,op,ctr⟩:=_root_.mem_nhds_iff.mp pay
  refine ⟨O,op,ctr,?_⟩
  intro f g x fx gx df dg same eq u v
  have a:=sub fx f x rfl df (same.mono fun _ h=>h.1) u v
  have b:=sub gx g x rfl dg (same.mono fun _ h=>h.2) u v
  have pos:R (f x)=R (g x):=eq.self_of_nhds
  have d:=eq.mfderiv_eq (I:=I) (I':=I)
  apply a.trans
  apply Eq.trans _ b.symm
  change A.actualNativeAngleMetric (R (f x)) (mfderiv I I (R∘f) x u) (mfderiv I I (R∘f) x v)=A.actualNativeAngleMetric (R (g x)) (mfderiv I I (R∘g) x u) (mfderiv I I (R∘g) x v)
  rw [pos,d]
  rfl
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.two_actual_maps_into_the_same_true_ordinary_horizon_with_the_same_angular_germ_have_identical_physical_pullback_forms_even_when_their_original_spacetime_events_differ
