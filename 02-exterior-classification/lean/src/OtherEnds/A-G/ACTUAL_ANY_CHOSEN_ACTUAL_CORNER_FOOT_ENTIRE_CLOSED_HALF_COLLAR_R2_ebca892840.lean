import TOD6_OTHER_END_ACTUAL_BOTH_TRUE_OUTGOING_SHEETS_OF_THE_ORIGINAL_SELECTED_DOUBLE_HORIZON_EDGE_HAVE_ONE_AND_THE_SAME_SMOOTH_CORNER_SCREEN_METRIC_IN_THEIR_GENUINE_GENERATOR_LABELS_ON_FIXED_POSITIVE_COLLARS_R4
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

theorem ClassificationInput.OriginalOneSideCornerJetBox.each_already_chosen_true_two_sided_corner_foot_chart_has_the_clock_column_in_the_full_physical_radical_and_the_angular_columns_equal_to_its_own_genuine_lip_metric_all_the_way_to_time_zero
    [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M} (D:H.OriginalOneSideCornerJetBox p)
    (upper:Bool) (F:OriginalCornerTransversePlane D.axis×ℝ→M):
    let V:=OriginalCornerTransversePlane D.axis
    let face:=if upper then H.Hplus else H.Hminus
    let I:=𝓘(ℝ,V×ℝ)
    (∀ᶠ y in 𝓝 (0:V),F (y,0)=D.actualAngularLipImmersion y) →
    (∀ᶠ b in 𝓝 (0:V×ℝ),ContMDiffAt I STModel ∞ F b ∧ (0<b.2→F b∈face ∧
      let L:=mfderiv I STModel F b;H.g (F b) (L (0,1)) (L (0,1))=0)) →
    ∃r>0,∀y∈ball (0:V) r,∀t∈Icc 0 r,(0<t→F (y,t)∈face) ∧
      let L:=mfderiv I STModel F (y,t)
      (∀w:V×ℝ,H.g (F (y,t)) (L (0,1)) (L w)=0) ∧
      ∀u v:V,H.g (F (y,t)) (L (u,0)) (L (v,0))=D.actualAngularLipMetric y u v:=by
  intro V face I baseline data
  let closed:=if upper then H.HplusClosed else H.HminusClosed
  have smooth:=data.mono (fun _ h=>h.1)
  have anchor:=the_zero_time_angular_metric_of_a_real_sheet_is_exactly_the_metric_of_the_genuine_joint_lip_immersion_to_which_its_zero_section_agrees_as_an_event_germ H F D.actualAngularLipImmersion 0 baseline (smooth.mono fun _ h=>h.mdifferentiableAt (by simp))
  have cert:∀ᶠ b in 𝓝 (0:V×ℝ),ContMDiffAt I STModel ∞ F b ∧
      (0<b.2→F b∈face ∧ F b∈closed ∧ let L:=mfderiv I STModel F b
        H.g (F b) (L (0,1)) (L (0,1))=0):=by
    filter_upwards [data] with b s
    refine ⟨s.1,?_⟩
    intro pos
    have fd:=s.2 pos
    have fc:F b∈closed:=by cases upper <;> exact fd.1.1
    exact ⟨fd.1,fc,fd.2⟩
  obtain ⟨s,sp,sup⟩:=Metric.nhds_basis_ball.mem_iff.mp cert
  obtain ⟨d,dp,dom⟩:=Metric.nhds_basis_ball.mem_iff.mp anchor
  let r:=min s d/2
  have rp:0<r:=div_pos (lt_min sp dp) (by norm_num)
  have rs:r<s:=by dsimp [r];linarith [min_le_left s d]
  have rd:r<d:=by dsimp [r];linarith [min_le_right s d]
  have inBox(y:V)(hy:y∈ball 0 r)(t:ℝ)(ht:t∈Icc 0 r):(y,t)∈ball (0:V×ℝ) s:=by
    change max (dist y 0) (dist t 0)<s
    have yy:dist y 0<r:=hy
    refine max_lt_iff.mpr ⟨yy.trans rs,?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1];exact ht.2.trans_lt rs
  refine ⟨r,rp,?_⟩
  intro y hy
  have openG(t:ℝ)(ht:t∈Icc 0 r):∀ᶠ b in 𝓝 (y,t),b∈ball (0:V×ℝ) s:=isOpen_ball.mem_nhds (inBox y hy t ht)
  have localS(t:ℝ)(ht:t∈Icc 0 r):∀ᶠ b in 𝓝 (y,t),ContMDiffAt I STModel ∞ F b:=(openG t ht).mono (fun _ hb=>(sup hb).1)
  have info(t:ℝ)(ht:t∈Ioo 0 r):F (y,t)∈face ∧
      ∀ᶠ b in 𝓝 (y,t),F b∈closed ∧ let L:=mfderiv I STModel F b
        H.g (F b) (L (0,1)) (L (0,1))=0:=by
    have hr:Icc 0 r⊆Icc 0 r:=Subset.rfl
    have hc:=Ioo_subset_Icc_self ht
    refine ⟨((sup (inBox y hy t hc)).2 ht.1).1,?_⟩
    have pos:∀ᶠ b:V×ℝ in 𝓝 (y,t),0<b.2:=(continuous_snd.tendsto (y,t)).eventually (isOpen_Ioi.mem_nhds ht.1)
    filter_upwards [pos,openG t hc] with b hbs wb
    exact ((sup wb).2 hbs).2
  let g:=fun t:ℝ=>fun u v:V×ℝ=>H.g (F (y,t)) (mfderiv I STModel F (y,t) u) (mfderiv I STModel F (y,t) v)
  have all:∀t∈Icc 0 r,∀u v:V×ℝ,g t u v=g 0 u v:=by
    cases upper
    · exact H.the_real_past_ordinary_half_sheet_transports_the_original_unreversed_screen_tensor_in_all_columns_right_to_its_own_true_corner_endpoint F y r localS info
    · exact H.a_smooth_sheet_family_that_is_physically_ordinary_only_on_its_open_positive_half_carries_the_same_actual_metric_in_all_native_columns_as_at_its_real_corner_endpoint F y r localS info
  let t₀:=r/2
  have inside:t₀∈Ioo 0 r:=by change 0<r/2 ∧ r/2<r;constructor <;> linarith
  have k0:∀w:V×ℝ,g t₀ (0,1) w=0:=by
    obtain ⟨ordinary,native⟩:=info t₀ inside
    have SS:∀ᶠ b in 𝓝 (y,t₀),ContMDiffAt I STModel (1+1) F b:=(localS t₀ (Ioo_subset_Icc_self inside)).mono (fun _ a=>a.of_le (by simp))
    cases upper
    · let H':=H.horizonTimeReverse
      have eq:H'.HplusClosed=H.HminusClosed:=H.horizonTimeReverse_future_horizon
      have memF:F (y,t₀)∈H'.Hplus:=⟨eq.symm ▸ ordinary.1,H.horizonTimeReverse_chronoFuture.symm ▸ ordinary.2⟩
      have face':∀ᶠ b in 𝓝 (y,t₀),F b∈H'.HplusClosed ∧ let L:=mfderiv I STModel F b
        H'.g (F b) (L (0,1)) (L (0,1))=0:=native.mono (fun _ k=>⟨eq.symm ▸ k.1,k.2⟩)
      exact (H'.the_true_quadratic_metric_and_radical_readings_on_any_actual_ordinary_chart_are_transported_at_the_given_parameter_point_without_recentring_the_chart_in_the_result F (y,t₀) (0,1) memF SS face').1
    · exact (H.the_true_quadratic_metric_and_radical_readings_on_any_actual_ordinary_chart_are_transported_at_the_given_parameter_point_without_recentring_the_chart_in_the_result F (y,t₀) (0,1) ordinary SS native).1
  intro t ht
  refine ⟨fun h=>((sup (inBox y hy t ht)).2 h).1,?_,?_⟩
  · intro w
    exact (all t ht (0,1) w).trans ((all t₀ (Ioo_subset_Icc_self inside) (0,1) w).symm.trans (k0 w))
  · intro u v
    exact (all t ht (u,0) (v,0)).trans (dom (ball_subset_ball rd.le hy) u v)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.each_already_chosen_true_two_sided_corner_foot_chart_has_the_clock_column_in_the_full_physical_radical_and_the_angular_columns_equal_to_its_own_genuine_lip_metric_all_the_way_to_time_zero
