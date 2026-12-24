import integration_tod3.RecoveryActualOriginalSectionDeterminesTheFullTwoSidedPhysicalClockOrbitChartBeforeAnyModel
namespace EMClassification.Tod3.Recovery
open Set Function Filter
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def knActualStationaryFlowAtMarkedClock {V:Type*} (φ:StationaryFlow V) (α:ℝ):StationaryFlow V where
  eval t x:=φ.eval (α*t) x
  zero x:=by rw [mul_zero,φ.zero]
  add r t x:=by rw [mul_add,φ.add]

theorem kn_actual_any_nonzero_real_clock_change_preserves_the_entire_saturation_of_each_set {V:Type*} (φ:StationaryFlow V) (α:ℝ) (nz:α≠0) (A:Set V):
    saturation (knActualStationaryFlowAtMarkedClock φ α) A=saturation φ A:=by
  ext x
  constructor
  · rintro ⟨t,y,hy,h⟩;exact ⟨α*t,y,hy,h⟩
  · rintro ⟨t,y,hy,h⟩
    refine ⟨t/α,y,hy,?_⟩
    change φ.eval (α*(t/α)) y=x
    rw [show α*(t/α)=t by field_simp];exact h

theorem kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain
    (H:ClassificationInput (M:=M) (S:=S)) (α:ℝ) (ap:0<α) (r:ℝ):
    DInfinity H.g H.timeDirection (knActualStationaryFlowAtMarkedClock H.flow α) H.selectedEnd.ι r=
    DInfinity H.g H.timeDirection H.flow H.selectedEnd.ι r:=by
  unfold DInfinity DOC
  rw [kn_actual_any_nonzero_real_clock_change_preserves_the_entire_saturation_of_each_set H.flow α ap.ne']

theorem kn_actual_positively_retimed_original_Killing_flow_really_has_the_rescaled_generator_at_every_real_time_and_event
    (H:ClassificationInput (M:=M) (S:=S)) (α:ℝ):
    Generates (knActualStationaryFlowAtMarkedClock H.flow α) (fun x=>α • H.T x):=by
  intro x
  let c:=fun t:ℝ=>H.flow.eval t x
  let r:=fun t:ℝ=>α*t
  have sc:ContMDiff RModel STModel ∞ c:=(H.complete_generator x).1
  have sr:ContMDiff RModel RModel ∞ r:=contMDiff_const.mul contMDiff_id
  refine ⟨sc.comp sr,?_⟩
  intro t
  have rt:HasDerivAt r α t:=by simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul α
  have d:=mfderiv_comp_apply (I:=RModel) (I':=RModel) (I'':=STModel) t
    (sc.contMDiffAt.mdifferentiableAt (by simp)) rt.differentiableAt.mdifferentiableAt (1:ℝ)
  change velocity (c ∘ r) t=α • H.T (c (r t))
  have old:velocity c (r t)=H.T (c (r t)):=(H.complete_generator x).2 _
  change (mfderiv RModel STModel (c ∘ r) t) (1:ℝ)=_
  rw [d,mfderiv_eq_fderiv,rt.hasFDerivAt.fderiv]
  let L:ℝ→L[ℝ]TVec (c (r t)):=mfderiv RModel STModel c (r t)
  have a:L (α • (1:ℝ))=α • H.T (c (r t)):=(L.map_smul α 1).trans (congrArg (fun v:TVec (c (r t))=>α • v) old)
  have one:(ContinuousLinearMap.toSpanSingleton ℝ α) (1:ℝ)=α • (1:ℝ):=by simp [smul_eq_mul]
  change L ((ContinuousLinearMap.toSpanSingleton ℝ α) 1)=_
  rw [one];exact a

def knActualInputAtPositiveMarkedStationaryClock
    (H:ClassificationInput (M:=M) (S:=S)) (α:ℝ) (ap:0<α):ClassificationInput (M:=M) (S:=S):=
  let φ:=knActualStationaryFlowAtMarkedClock H.flow α
  let T:=fun x:M=>α • H.T x
  let region:=kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α ap H.R
  { H with T:=T,flow:=φ
           flow_smooth:= H.flow_smooth.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
           complete_generator:=kn_actual_positively_retimed_original_Killing_flow_really_has_the_rescaled_generator_at_every_real_time_and_event H α
           metric_stationary:=fun t=>H.metric_stationary (α*t)
           field_stationary:=fun t=>H.field_stationary (α*t)
           future_tail:=by
             intro x hx
             obtain ⟨tim,dir⟩:=H.future_tail x hx
             constructor
             · change H.g _ (α • H.T _) (α • H.T _)<0
               rw [(H.g (H.selectedEnd.ι x) (α • H.T (H.selectedEnd.ι x))).map_smul, (H.g (H.selectedEnd.ι x)).map_smul]
               exact mul_neg_of_pos_of_neg ap (mul_neg_of_pos_of_neg ap tim)
             · change H.g _ (α • H.T _) (H.timeDirection _)<0
               rw [(H.g (H.selectedEnd.ι x)).map_smul]
               exact mul_neg_of_pos_of_neg ap dir
           globally_hyperbolic:=region.symm ▸ H.globally_hyperbolic
           horizon_nonempty:=region.symm ▸ H.horizon_nonempty
           slice_edge_exterior:=region.symm ▸ H.slice_edge_exterior }

theorem kn_actual_THE_original_selected_end_original_cut_entire_original_metric_and_entire_original_Maxwell_field_are_unchanged_in_the_normalized_input
    (H:ClassificationInput (M:=M) (S:=S)) (α:ℝ) (ap:0<α):
    let H':=knActualInputAtPositiveMarkedStationaryClock H α ap
    H'.g=H.g ∧ H'.F=H.F ∧ H'.T=(fun x=>α • H.T x) ∧ H'.selectedEnd.ι=H.selectedEnd.ι ∧
    H'.cut.inclusion=H.cut.inclusion ∧ H'.endCount=H.endCount ∧ H'.outside=H.outside ∧ ∀r:ℝ,
      DInfinity H'.g H'.timeDirection H'.flow H'.selectedEnd.ι r=DInfinity H.g H.timeDirection H.flow H.selectedEnd.ι r:=by
  intro H'
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α ap H.R,kn_actual_positive_rescaling_of_the_original_stationary_clock_preserves_every_original_far_domain H α ap⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_THE_original_selected_end_original_cut_entire_original_metric_and_entire_original_Maxwell_field_are_unchanged_in_the_normalized_input
