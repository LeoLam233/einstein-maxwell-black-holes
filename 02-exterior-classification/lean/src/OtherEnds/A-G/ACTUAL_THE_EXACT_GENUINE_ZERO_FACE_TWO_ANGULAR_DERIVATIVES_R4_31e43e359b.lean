import TOD6_OTHER_END_ACTUAL_AT_EVERY_ACTUAL_ORDINARY_HORIZON_EVENT_THE_SAME_NATIVE_NULL_FOLIATION_ROOM_HAS_BOTH_PHYSICAL_CHART_INVERSES_AND_READS_ITS_OWN_TWO_ANGULAR_LABELS_ON_ALL_REAL_NULL_ARCS_R4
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

theorem a_actual_differentiable_native_chart_change_which_preserves_its_radial_zero_face_restricts_on_the_actual_screen_in_both_its_height_and_angular_derivative_rows
    (Z:OriginalGeneratorTubeParameters→OriginalGeneratorTubeParameters) (zd:DifferentiableAt ℝ Z 0)
    (face:∀ᶠ n in 𝓝 (0:OriginalGeneratorTubeParameters),n.2.2=0 → (Z n).2.2=0):
    ∀b:ℝ×ℝ, (fderiv ℝ Z 0 (0,(b,0))).2.2=0 ∧
      fderiv ℝ (fun y:ℝ×ℝ=>(Z (0,(y,0))).2.1) 0 b=(fderiv ℝ Z 0 (0,(b,0))).2.1:=by
  let i:(ℝ×ℝ)→L[ℝ]OriginalGeneratorTubeParameters:=(0:(ℝ×ℝ)→L[ℝ]ℝ).prod ((ContinuousLinearMap.id ℝ (ℝ×ℝ)).prod (0:(ℝ×ℝ)→L[ℝ]ℝ))
  let a:OriginalGeneratorTubeParameters→L[ℝ](ℝ×ℝ):=(ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let r:OriginalGeneratorTubeParameters→L[ℝ]ℝ:=(ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have i0:i 0=0:=i.map_zero
  have dz:HasFDerivAt Z (fderiv ℝ Z 0) (i 0):=by rw [i0];exact zd.hasFDerivAt
  have core:=dz.comp (0:ℝ×ℝ) i.hasFDerivAt
  have zero:r ∘ Z ∘ i=ᶠ[𝓝 (0:ℝ×ℝ)] fun _=>0:=by
    have it:Tendsto i (𝓝 0) (𝓝 0):=i0 ▸ i.continuous.continuousAt.tendsto
    filter_upwards [it.eventually face] with y h
    exact h rfl
  have dr:HasFDerivAt (r ∘ Z ∘ i) (r.comp ((fderiv ℝ Z 0).comp i)) (0:ℝ×ℝ):=r.hasFDerivAt.comp 0 core
  have ar:HasFDerivAt (a ∘ Z ∘ i) (a.comp ((fderiv ℝ Z 0).comp i)) (0:ℝ×ℝ):=a.hasFDerivAt.comp 0 core
  have R:r.comp ((fderiv ℝ Z 0).comp i)=0:=(dr.congr_of_eventuallyEq zero.symm).unique (hasFDerivAt_const (c:=(0:ℝ)) (x:=(0:ℝ×ℝ)))
  intro b
  exact ⟨DFunLike.congr_fun R b,DFunLike.congr_fun ar.fderiv b⟩
end
end EMClassification
#print axioms EMClassification.a_actual_differentiable_native_chart_change_which_preserves_its_radial_zero_face_restricts_on_the_actual_screen_in_both_its_height_and_angular_derivative_rows
