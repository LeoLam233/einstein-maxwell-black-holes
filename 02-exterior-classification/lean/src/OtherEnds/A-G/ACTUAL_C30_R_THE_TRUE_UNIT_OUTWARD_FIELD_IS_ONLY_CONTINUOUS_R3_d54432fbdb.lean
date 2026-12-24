import TOD6_OTHER_END_ACTUAL_C30R_EVERY_GENUINE_AFFINE_CLOCK_CUT_OF_THE_ORIGINAL_SMOOTH_HORIZON_OWNS_ITS_UNIQUE_OUTWARD_NULL_NORMAL_WITH_THE_UNIT_NEW_TIME_PAIRING_R2
import TOD6_OTHER_END_ACTUAL_THE_GENUINE_NONORTHOGONAL_PHYSICAL_TRANSVERSE_HAS_A_SMOOTH_LOCAL_CHART_READING_FROM_ITS_TRUE_METRIC_AND_FOUR_NATIVE_SLOTS_AT_EACH_ACTUAL_DISK_EVENT_R2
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

theorem ClassificationInput.the_true_unit_outward_null_normal_of_the_clock_cut_is_jointly_smooth_in_its_actual_spacetime_chart_from_the_three_smooth_generator_and_screen_slots_without_assuming_a_smooth_time_orientation_field
    (H:ClassificationInput (M:=M) (S:=S)) {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b:E→M)(k X Y:(z:E)→TVec (b z))(r:E)(j:M)
    (bc:ContinuousAt b r)(fit:b r∈(extChartAt STModel j).source)
    (base:ContDiffAt ℝ ∞ (fun z=>extChartAt STModel j (b z)) r)
    (ks:ContDiffAt ℝ ∞ (fun z=>chartForward j (b z) (k z)) r)
    (xs:ContDiffAt ℝ ∞ (fun z=>chartForward j (b z) (X z)) r)
    (ys:ContDiffAt ℝ ∞ (fun z=>chartForward j (b z) (Y z)) r)
    (actual:∀ᶠ z in 𝓝 r, H.g (b z) (k z) (k z)=0 ∧ H.g (b z) (k z) (X z)=0 ∧ H.g (b z) (k z) (Y z)=0 ∧
        H.g (b z) (k z) (H.timeDirection (b z))<0 ∧ 0<horizonScreenGramDet (H.g (b z)) (X z) (Y z)):
    ContDiffAt ℝ ∞ (fun z=>chartForward j (b z) (H.originalHorizonPhysicalTransverse (b z) (k z) (X z) (Y z) (H.timeDirection (b z)))) r:=by
  let e:=extChartAt STModel j
  let t:=chartForward j (b r) (H.timeDirection (b r))
  let V(z:E):TVec (b z):=chartBackward j (b z) t
  have v0:V r=H.timeDirection (b r):=chartBackward_forward j _ fit _
  have src:∀ᶠ z in 𝓝 r,b z∈e.source:=bc.eventually ((isOpen_extChartAt_source j).mem_nhds fit)
  have vs:ContDiffAt ℝ ∞ (fun z=>chartForward j (b z) (V z)) r:=
    (show ContDiffAt ℝ ∞ (fun _:E=>t) r from contDiffAt_const).congr_of_eventuallyEq (src.mono (fun z hz=>chartForward_backward j _ hz t))
  obtain ⟨_,_,_,time,gram⟩:=actual.self_of_nhds
  have pair:H.g (b r) (k r) (V r)≠0:=by rw [v0];exact time.ne
  have nv:=H.other_end_actual_canonical_physical_past_transverse_is_jointly_smooth_in_its_native_slots b k X Y V r j bc fit base ks xs ys vs pair gram.ne'
  let g:=fun z:E=>chartB (coordTensor H.g j) (e (b z))
  have sg:ContDiffAt ℝ ∞ g r:=by
    let C:=fun z:E=>e (b z)
    have s₀:ContDiffAt ℝ ∞ (chartB (coordTensor H.g j)) (C r):=(actualChartB_smooth H.g H.g_smooth j).contDiffAt ((isOpen_extChartAt_target j).mem_nhds (e.map_source fit))
    have cc:ContDiffAt ℝ ∞ C r:=base
    change ContDiffAt ℝ ∞ (chartB (coordTensor H.g j) ∘ C) r
    exact s₀.comp r cc
  let slot:=fun z:E=>g z (chartForward j (b z) (k z)) t
  have sc:ContinuousAt slot r:=((sg.clm_apply ks).clm_apply (contDiffAt_const (c:=t))).continuousAt
  have val(z:E)(hz:b z∈e.source):slot z=H.g (b z) (k z) (V z):=by
    change chartB (coordTensor H.g j) (e (b z)) (chartForward j (b z) (k z)) t=_
    rw [chartB_read_at_source H.g j (b z) hz,chartBackward_forward j (b z) hz]
  have zero:slot r≠0:=(val r fit).trans_ne pair
  apply nv.congr_of_eventuallyEq
  filter_upwards [actual,src,sc.eventually_ne zero] with z geom here nz
  obtain ⟨h0,hx,hy,hT,gr⟩:=geom
  have pv:H.g (b z) (k z) (V z)≠0:=(val z here).symm.trans_ne nz
  let B:ChartBilinear:=H.g (b z)
  have accepted:=horizon_generator_null_nonorthogonal_slots B (k z) (X z) (Y z) (H.timeDirection (b z)) (actualMetric_symmetry H.g H.lorentz (b z)) h0 hx hy hT.ne gr.ne'
  have uni:=other_end_actual_the_four_true_null_and_nonorthogonal_screen_slots_fix_the_transverse_vector_uniquely B (k z) (X z) (Y z) (V z) (actualMetric_symmetry H.g H.lorentz (b z)) h0 hx hy pv gr.ne'
  exact congrArg (chartForward j (b z)) (uni.2 _ accepted.1 accepted.2.1 accepted.2.2.1 accepted.2.2.2)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_unit_outward_null_normal_of_the_clock_cut_is_jointly_smooth_in_its_actual_spacetime_chart_from_the_three_smooth_generator_and_screen_slots_without_assuming_a_smooth_time_orientation_field
