import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_NORMALIZED_NULL_GENERATOR_WITH_ITS_REAL_CONNECTION_RATE_TRANSPORTS_EVERY_INITIAL_ORTHONORMAL_SCREEN_PAIR_FOR_ALL_TIME_AND_RETAINS_ITS_NATIVE_RADICAL_DERIVATIVE
import TOD6_OTHER_END_ACTUAL_THE_PHYSICAL_OBSERVER_NORMALIZED_GENERATOR_IS_ITSELF_A_THIRD_TRANSPORTED_SLOT_OF_THE_SAME_SMOOTH_AUTONOMOUS_FRAME_FIELD_ON_THE_ORIGINAL_MARKED_PHASE_SPACE
open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Joint phase in the original physical charts. The velocity is carried
as a phase coordinate in its own right; no derivative of a field L
away from the orbit appears. -/
def writtenOriginalMarkedFrame (β:ℝ→M) (L:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel)
    (j:M) (t:ℝ) : OriginalMarkedFrameState :=
  (((extChartAt STModel j) (β t),chartForward j (β t) (L (β t))),
    (chartForward j (β t) (E 0 t),chartForward j (β t) (E 1 t)))

theorem ClassificationInput.other_end_actual_owned_all_time_screen_pair_lifts_the_same_physical_generator_to_its_joint_smooth_marked_frame_equation
    (H:ClassificationInput (M:=M) (S:=S)) (β:ℝ→M) (hβ:Continuous β) (L:(q:M)→TVec q)
    (lam:(q:M)→TVec q→L[ℝ]ℝ) (hLam:∀ j:M,∀ z∈(extChartAt STModel j).target,ContDiffAt ℝ ∞ (horizonFrameWrittenCovector lam j) z)
    (hOne:∀ s:ℝ,lam (β s) (L (β s))=1) (κ:ℝ→ℝ)
    (hRad:∀ s:ℝ,∀ j:M,β s∈(extChartAt STModel j).source →
      let v:=fun t:ℝ => chartForward j (β t) (L (β t))
      HasDerivAt ((extChartAt STModel j) ∘ β) (v s) s ∧
      ∃ d:SpaceTimeModel,HasDerivAt v d s ∧
        d+chartGamma (coordTensor H.g j) (extChartAt STModel j (β s)) (v s) (v s)=κ s • v s)
    (e:Fin 2→TVec (β 0)) (hE:H.OwnsCompleteOriginalScreenPairFrom β L lam e) :
    ∃ E:Fin 2→ℝ→SpaceTimeModel,(∀ i,E i 0=e i) ∧
      (∀ i t,lam (β t) (E i t)=0 ∧ H.g (β t) (L (β t)) (E i t)=0) ∧
      (∀ i l t,H.g (β t) (E i t) (E l t)=if i=l then 1 else 0) ∧
      ∀ s:ℝ,∀ j:M,β s∈(extChartAt STModel j).source →
        let G:=coordTensor H.g j
        let P:=horizonFrameWrittenCovector lam j
        let q:=writtenOriginalMarkedFrame β L E j
        HasDerivAt q (originalMarkedFrameField G P (q s)) s ∧
        ContDiffAt ℝ ∞ (originalMarkedFrameField G P) (q s) ∧
        κ s= -(horizonGeneratorCovectorDerivative G P (q s).1.1 (q s).1.2 (q s).1.2) := by
  obtain ⟨E,hE₀,hC,hG,hODE⟩:=hE
  refine ⟨E,hE₀,hC,hG,?_⟩
  intro s j hj
  let G:=coordTensor H.g j
  let P:=horizonFrameWrittenCovector lam j
  let x:=(extChartAt STModel j) ∘ β
  let v:=fun t:ℝ => chartForward j (β t) (L (β t))
  let u:=fun (i:Fin 2) (t:ℝ) => chartForward j (β t) (E i t)
  have hsrc : ∀ᶠ t:ℝ in 𝓝 s,β t∈(extChartAt STModel j).source :=
    hβ.continuousAt.eventually ((isOpen_extChartAt_source j).eventually_mem hj)
  have hOne' : ∀ᶠ t:ℝ in 𝓝 s,P (x t) (v t)=1 := by
    filter_upwards [hsrc] with t ht
    exact (horizon_frame_written_covector_physical_read lam j (β t) ht (L (β t))).trans (hOne t)
  obtain ⟨hx,d,hd,hRec⟩:=hRad s j hj
  have hP:=hLam j (x s) ((extChartAt STModel j).map_source hj)
  obtain ⟨hκ,hv⟩:=other_end_actual_true_radical_normalized_velocity_is_a_third_slot_of_the_native_carried_frame_equation
    G P x v s (κ s) d hx hd (hP.differentiableAt (by simp)) hOne' hRec
  have hu (i:Fin 2) : HasDerivAt (u i) (originalMarkedFrameSlot G P (x s) (v s) (u i s)) s := by
    have hd':=(hODE i s j hj).1
    apply hd'.congr_deriv
    change horizonGeneratorFrameLinear G (horizonFrameWrittenGenerator L j) P (x s) (u i s)=_
    rw [horizon_generator_frame_linear_reads]
    unfold horizonGeneratorFrameVelocity originalMarkedFrameSlot
    rw [show horizonFrameWrittenGenerator L j (x s)=v s from horizon_frame_written_generator_physical_read L j (β s) hj]
  refine ⟨(hx.prodMk hv).prodMk ((hu 0).prodMk (hu 1)),?_,hκ⟩
  exact other_end_actual_native_carried_velocity_and_screen_frame_field_is_smooth_on_its_original_phase_space
    G P _ hP (actualChartGamma_smooth H.g H.g_smooth H.lorentz j |>.contDiffAt ((isOpen_extChartAt_target j).mem_nhds ((extChartAt STModel j).map_source hj)))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_owned_all_time_screen_pair_lifts_the_same_physical_generator_to_its_joint_smooth_marked_frame_equation
