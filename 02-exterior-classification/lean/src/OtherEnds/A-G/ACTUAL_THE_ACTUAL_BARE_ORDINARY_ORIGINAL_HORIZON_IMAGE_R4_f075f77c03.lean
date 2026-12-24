import TOD6_OTHER_END_ACTUAL_THE_REAL_ORDINARY_HORIZON_HAS_AN_ACTUAL_THREE_PARAMETER_GENERATOR_LABEL_CHART_WITH_THE_TRUE_HORIZON_AS_THE_EXACT_ZERO_TRANSVERSE_LEVEL_AND_PHYSICAL_SCREEN_READINGS_R5
import TOD6_OTHER_END_ACTUAL_THE_TIME_LINES_OF_THE_EXACT_HEIGHT_ZERO_GENERATOR_CHART_ARE_ITS_OWN_TRUE_METRIC_RADICAL_ORBITS_THROUGH_EVERY_NEARBY_SCREEN_LABEL_R2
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

theorem ClassificationInput.the_original_ordinary_sheet_has_its_own_true_nonstationary_two_label_local_parametrization_by_genuine_nonzero_null_lines
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (ordinary:p∈H.Hplus):
    ∃ V:Set M,IsOpen V ∧ p∈V ∧ ∃ D:H.ActualHorizonGraphBox p V,D.OriginalSmoothPhysicalHorizon ∧
      ∃(W:SpaceTimeModel→OriginalGeneratorTubeParameters)(U:OriginalGeneratorTubeParameters→SpaceTimeModel),
        let e:=extChartAt STModel p
        let f:=horizonActualGraphDefining D.b
        let G:=nullFluxBoxMetric (coordTensor H.g p) (e p) D.L
        let Z:=chartGradient G f
        W 0=0 ∧ U 0=0 ∧ ContDiffAt ℝ (1+1) W 0 ∧ ContDiffAt ℝ (1+1) U 0 ∧
        (∀ᶠ y:SpaceTimeModel in 𝓝 0,U (W y)=y) ∧
        (∀ᶠ y:SpaceTimeModel in 𝓝 0,f y=0→fderiv ℝ W y (Z y)=(1,(0,0))) ∧
        ∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,W (U q)=q ∧
          (e.symm (e p+D.L (U q))∈H.HplusClosed ↔ q.2.2=0) ∧
          (q.2.2=0 → Z (U q)≠0 ∧ chartB G (U q) (Z (U q)) (Z (U q))=0 ∧
            HasDerivAt (fun s:ℝ=>U (s,q.2)) (Z (U q)) q.1):=by
  obtain ⟨V,op,mem,D,regular,_,_,_,W,U,_,_,_,_,w0,u0,wc,uc,left,right,_⟩:=
    H.the_native_original_ordinary_sheet_has_a_true_two_label_generator_chart_whose_full_zero_section_is_exactly_the_actual_horizon p ordinary.1 ordinary.2
  let e:=extChartAt STModel p
  let f:=horizonActualGraphDefining D.b
  let G:=nullFluxBoxMetric (coordTensor H.g p) (e p) D.L
  let Z:=chartGradient G f
  have un:Tendsto U (𝓝 0) (𝓝 0):=u0 ▸ uc.continuousAt.tendsto
  have r0:∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,W (U q)=q ∧ f (U q)=q.2.2:=by
    filter_upwards [right,un.eventually left] with q hq h
    exact ⟨hq.1,h.2.1.symm.trans (congrArg (fun v:OriginalGeneratorTubeParameters=>v.2.2) hq.1)⟩
  have l0:=left.mono fun _ h=>h.1
  have rates:=left.mono fun _ h=>h.2.2.2
  have jet:=the_actual_inverse_of_an_adapted_true_horizon_chart_integrates_the_genuine_metric_normal_on_every_nearby_zero_section_time_line W U Z f u0 wc uc l0 r0 rates
  obtain ⟨_,_,face⟩:=D.the_true_four_dimensional_height_is_a_regular_defining_function_for_the_physical_horizon_and_its_metric_gradient_is_tangent_along_the_full_germ regular
  refine ⟨V,op,mem,D,regular,W,U,w0,u0,wc,uc,l0,rates,?_⟩
  filter_upwards [right,r0,jet,un.eventually rates,un.eventually face,un.eventually (closedBall_mem_nhds (0:SpaceTimeModel) D.radius_pos)] with q hq sq jd j s b
  refine ⟨hq.1,hq.2,?_⟩
  intro zero
  have fy:f (U q)=0:=sq.2.trans zero
  have n:Z (U q)≠0:=by
    intro bad
    have jj:fderiv ℝ W (U q) (Z (U q))=(1,(0,0)):=j fy
    rw [bad,map_zero] at jj
    exact zero_ne_one (congrArg (fun z:OriginalGeneratorTubeParameters=>z.1) jj)
  have src:=D.written_box (U q) b
  have det:IsUnit (G (U q)).det:=isUnit_iff_ne_zero.mpr
    (nullArea_affineMetric_det_negative _ _ _ _ (actualWritten_lorentz_det_negative H.g H.lorentz p src)).ne
  exact ⟨n,(chartGradient_pair G f (U q) (Z (U q)) det).trans (s.2 fy),jd zero⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_original_ordinary_sheet_has_its_own_true_nonstationary_two_label_local_parametrization_by_genuine_nonzero_null_lines
