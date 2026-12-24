import TOD6_OTHER_END_ACTUAL_ON_EVERY_GENUINE_ORDINARY_SPACETIME_SHEET_THE_QUADRATIC_PHYSICAL_SCREEN_METRIC_OF_ANY_NATIVE_PARAMETER_SPACE_HAS_ZERO_DERIVATIVE_IN_AN_ARBITRARY_ACTUAL_NULL_COLUMN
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

theorem ClassificationInput.the_true_quadratic_metric_and_radical_readings_on_any_actual_ordinary_chart_are_transported_at_the_given_parameter_point_without_recentring_the_chart_in_the_result
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (H:ClassificationInput (M:=M) (S:=S)) (B:E→M) (z w:E)
    (ordinary:B z∈H.Hplus) (reg:∀ᶠ y in 𝓝 z,ContMDiffAt 𝓘(ℝ,E) STModel (1+1) B y)
    (face:∀ᶠ y in 𝓝 z,B y∈H.HplusClosed ∧ let L:=mfderiv 𝓘(ℝ,E) STModel B y
        H.g (B y) (L w) (L w)=0):
    let γ:=fun y:E=>fun u v:E=>H.g (B y) (mfderiv 𝓘(ℝ,E) STModel B y u) (mfderiv 𝓘(ℝ,E) STModel B y v)
    (∀v:E,γ z w v=0) ∧ ∀v:E,fderiv ℝ (fun x:E=>γ x v v) z w=0:=by
  let I:=𝓘(ℝ,E)
  let f:=fun y:E=>z+y
  let C:=B ∘ f
  have fz:f 0=z:=add_zero z
  have fc(y:E):ContDiffAt ℝ (1+1) f y:=contDiffAt_const.add contDiffAt_id
  have fj(y:E):HasFDerivAt f (ContinuousLinearMap.id ℝ E) y:=(hasFDerivAt_id y).const_add z
  have ft:Tendsto f (𝓝 (0:E)) (𝓝 z):=fz ▸ (fc 0).continuousAt.tendsto
  have regC:∀ᶠ y in 𝓝 (0:E),ContMDiffAt I STModel (1+1) C y:=by
    filter_upwards [ft.eventually reg] with y b
    exact b.comp y (contMDiffAt_iff_contDiffAt.mpr (fc y))
  have columns:∀ᶠ y in 𝓝 (0:E),∀v:E,mfderiv I STModel C y v=mfderiv I STModel B (f y) v:=by
    filter_upwards [ft.eventually reg] with y rr
    intro v
    have fd:MDifferentiableAt I I f y:=mdifferentiableAt_iff_differentiableAt.mpr (fj y).differentiableAt
    change mfderiv I STModel (B ∘ f) y v=_
    rw [mfderiv_comp y (rr.mdifferentiableAt (by decide)) fd,mfderiv_eq_fderiv,(fj y).fderiv]
    rfl
  have here:C 0∈H.Hplus:=by change B (f 0)∈_;rw [fz];exact ordinary
  have fd:∀ᶠ y in 𝓝 (0:E),C y∈H.HplusClosed ∧ let L:=mfderiv I STModel C y
      H.g (C y) (L w) (L w)=0:=by
    filter_upwards [ft.eventually face,columns] with y j col
    exact ⟨j.1,by change H.g (B (f y)) (mfderiv I STModel C y w) (mfderiv I STModel C y w)=0;rw [col];exact j.2⟩
  obtain ⟨rad,transport⟩:=(H.on_an_arbitrary_genuine_smooth_ordinary_horizon_parametrization_the_directional_derivative_of_every_true_quadratic_screen_is_zero_in_any_pointwise_null_source_direction C w here regC fd).self_of_nhds
  let γ:=fun y:E=>fun u v:E=>H.g (B y) (mfderiv I STModel B y u) (mfderiv I STModel B y v)
  let G:=fun y:E=>fun u v:E=>H.g (C y) (mfderiv I STModel C y u) (mfderiv I STModel C y v)
  have reads:∀ᶠ y in 𝓝 (0:E),∀u v:E,G y u v=γ (f y) u v:=by
    filter_upwards [columns] with y col
    intro u v
    change H.g (B (f y)) (mfderiv I STModel C y u) (mfderiv I STModel C y v)=_
    exact congrArg₂ (fun a b=>H.g (B (f y)) a b) (col u) (col v)
  constructor
  · intro v
    have r:G 0 w v=0:=rad v
    have same:G 0 w v=γ z w v:=(reads.self_of_nhds w v).trans (congrArg (fun y:E=>γ y w v) fz)
    exact same.symm.trans r
  · intro v
    let β:=fun y:E=>γ y v v
    have eq:(fun y:E=>G y v v)=ᶠ[𝓝 (0:E)] fun y:E=>β (z+y):=reads.mono (fun _ o=>o v v)
    have k:fderiv ℝ (fun y:E=>G y v v) 0 w=0:=transport v
    rw [eq.fderiv_eq,fderiv_comp_add_left (f:=β) (x:=0) z,add_zero] at k
    exact k

end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_quadratic_metric_and_radical_readings_on_any_actual_ordinary_chart_are_transported_at_the_given_parameter_point_without_recentring_the_chart_in_the_result
