import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_SMOOTH_HEIGHT_IN_THE_ACTUAL_FOUR_DIMENSIONAL_CHART_CUTS_OUT_THE_PHYSICAL_HORIZON_EXACTLY_AND_ITS_OWN_GRADIENT_ANNIHILATES_IT_ON_THE_WHOLE_SHEET_GERM_R3
import TOD6_OTHER_END_ACTUAL_THE_SAME_REAL_ORDINARY_HORIZON_AND_SCREEN_LABELS_HAVE_MUTUALLY_INVERSE_CHARTS_SMOOTH_OF_ALL_ORDERS_ON_FIXED_OPEN_NEIGHBORHOODS_NOT_JUST_AT_THEIR_CENTER_R2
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

theorem ClassificationInput.the_original_ordinary_sheet_has_its_own_true_all_orders_generator_chart_and_keeps_its_normalized_physical_screen_on_those_same_native_transverse_time_lines
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (ordinary:p∈H.Hplus):
    ∃ V:Set M,IsOpen V ∧ p∈V ∧ ∃ D:H.ActualHorizonGraphBox p V,D.OriginalSmoothPhysicalHorizon ∧
      ∃(k X Y:TVec p)(W:SpaceTimeModel→OriginalGeneratorTubeParameters)(U:OriginalGeneratorTubeParameters→SpaceTimeModel),
        let e:=extChartAt STModel p
        let f:=horizonActualGraphDefining D.b
        let G:=nullFluxBoxMetric (coordTensor H.g p) (e p) D.L
        let Z:=chartGradient G f
        H.g p k k=0 ∧ k≠0 ∧ LightScreen (H.g p) k X Y ∧
        (∀v:TVec p,let x:=fderiv ℝ W 0 (D.L.symm (chartForward p p v));x.2.2=H.g p k v ∧ x.2.1=(H.g p X v,H.g p Y v)) ∧
        (∀ᶠ y:SpaceTimeModel in 𝓝 0,ContDiffAt ℝ ∞ W y) ∧ (∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,ContDiffAt ℝ ∞ U q) ∧
        W 0=0 ∧ U 0=0 ∧ ContDiffAt ℝ (1+1) W 0 ∧ ContDiffAt ℝ (1+1) U 0 ∧
        (∀ᶠ y:SpaceTimeModel in 𝓝 0,U (W y)=y) ∧
        (∀ᶠ y:SpaceTimeModel in 𝓝 0,f y=0→fderiv ℝ W y (Z y)=(1,(0,0))) ∧
        ∀ᶠ q:OriginalGeneratorTubeParameters in 𝓝 0,W (U q)=q ∧
          (e.symm (e p+D.L (U q))∈H.HplusClosed ↔ q.2.2=0) ∧
          (q.2.2=0 → Z (U q)≠0 ∧ chartB G (U q) (Z (U q)) (Z (U q))=0 ∧
            HasDerivAt (fun s:ℝ=>U (s,q.2)) (Z (U q)) q.1):=by
  obtain ⟨V,op,mem,D,regular,k,X,Y,W,U,nul,nonzero,screen,_,w0,u0,wInf,uInf,ww,uu,left,right,rows⟩:=
    H.the_native_original_ordinary_sheet_has_a_true_two_label_generator_chart_whose_full_zero_section_is_exactly_the_actual_horizon_at_full_original_smoothness_on_two_fixed_open_neighborhoods p ordinary.1 ordinary.2
  have wc:ContDiffAt ℝ (1+1) W 0:=wInf.of_le (by simp)
  have uc:ContDiffAt ℝ (1+1) U 0:=uInf.of_le (by simp)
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
  refine ⟨V,op,mem,D,regular,k,X,Y,W,U,nul,nonzero,screen,rows,ww,uu,w0,u0,wc,uc,l0,rates,?_⟩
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
#print axioms EMClassification.ClassificationInput.the_original_ordinary_sheet_has_its_own_true_all_orders_generator_chart_and_keeps_its_normalized_physical_screen_on_those_same_native_transverse_time_lines
