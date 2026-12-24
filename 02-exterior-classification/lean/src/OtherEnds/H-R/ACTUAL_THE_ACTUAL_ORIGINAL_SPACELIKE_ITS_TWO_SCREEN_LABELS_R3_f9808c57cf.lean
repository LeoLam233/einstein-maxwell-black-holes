import TOD6_OTHER_END_ACTUAL_A_GENUINE_SMOOTH_NORMALIZED_CUT_EQUATION_OWNING_ITS_TRUE_NONZERO_VERTICAL_DERIVATIVE_GIVES_THE_EXACT_FULLY_SMOOTH_SCREEN_HEIGHT_GERM_OF_THE_SAME_PHYSICAL_SECTION
import TOD6_OTHER_END_ACTUAL_AT_EVERY_ACTUAL_ORIGINAL_CUT_POINT_THE_SAME_EMBEDDED_SPACELIKE_CUT_HAS_A_SMOOTH_EXACT_DEFINING_FUNCTION_NORMALIZED_ON_ANY_CHOSEN_NONZERO_PHYSICAL_NULL_COLUMN_R2
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_COMPLETE_STATIONARY_FLOW_READ_IN_ANY_ONE_ACTUAL_CHART_HAS_ITS_TRUE_PHYSICAL_KILLING_VELOCITY_AT_EVERY_NATIVE_TIME_R3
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

theorem ClassificationInput.every_true_null_foliation_transverse_to_the_original_spacelike_cut_has_exactly_one_smooth_germ_of_generator_times_above_its_own_angular_coordinates
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (H:ClassificationInput (M:=M) (S:=S)) (x:S) (C:E×ℝ→M) (b:E) (t:ℝ)
    (hit:C (b,t)=H.cut.inclusion x) (reg:ContMDiffAt 𝓘(ℝ,E×ℝ) STModel ∞ C (b,t))
    (nonnull:let v:=mfderiv 𝓘(ℝ,E×ℝ) STModel C (b,t) (0,1);v≠0 ∧ H.g (H.cut.inclusion x) v v=0):
    ∃h:E→ℝ,h b=t ∧ ContDiffAt ℝ ∞ h b ∧ (∀ᶠ z in 𝓝 (b,t),C z∈range H.cut.inclusion ↔ z.2=h z.1):=by
  let p:=H.cut.inclusion x
  let e:=extChartAt STModel p
  let I:=𝓘(ℝ,E×ℝ)
  let F:=e ∘ C
  let V:TVec p:=mfderiv I STModel C (b,t) (0,1)
  let K:=chartForward p p V
  have src:p∈e.source:=mem_extChartAt_source p
  have nc:C (b,t)=p:=hit
  have eReg:ContMDiffAt STModel STModel ∞ e p:=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using src)
  have ec:ContMDiffAt STModel STModel ∞ e (C (b,t)):=by rw [nc];exact eReg
  have fsm:ContDiffAt ℝ ∞ F (b,t):=contMDiffAt_iff_contDiffAt.mp (ec.comp (b,t) reg)
  have f0:F (b,t)=e p:=congrArg e nc
  have df:fderiv ℝ F (b,t) (0,1)=K:=by
    have h:=mfderiv_comp_apply_of_eq (b,t) (eReg.mdifferentiableAt (by simp)) (reg.mdifferentiableAt (by simp)) nc ((0,1):E×ℝ)
    rwa [mfderiv_eq_fderiv] at h
  have ne:K≠0:=by
    intro bad;apply nonnull.1
    have eq:=chartBackward_forward p p src V
    change chartBackward p p K=V at eq
    have m0:chartBackward p p 0=0:=(mfderiv STModel STModel (extChartAt STModel p).symm (e p)).map_zero
    exact eq.symm.trans ((congrArg (chartBackward p p) bad).trans m0)
  have nl:chartB (coordTensor H.g p) (e p) K K=0:=by
    rw [chartB_read_at_source _ p p src]
    change H.g p (chartBackward p p (chartForward p p V)) (chartBackward p p (chartForward p p V))=0
    have ib:chartBackward p p (chartForward p p V)=V:=chartBackward_forward p p src V
    exact (congrArg (fun u:TVec p=>H.g p u u) ib).trans nonnull.2
  obtain ⟨ρ,zr,hρ,dρ,germ⟩:=H.other_end_actual_any_true_null_ray_at_an_original_spacelike_cut_point_normalizes_an_exact_smooth_defining_germ_for_that_same_cut x K ne nl
  let S₀:=C ⁻¹' range H.cut.inclusion
  let D:=ρ ∘ F
  have rh:ContDiffAt ℝ ∞ ρ (F (b,t)):=f0.symm ▸ hρ
  have Dreg:ContDiffAt ℝ ∞ D (b,t):=rh.comp (b,t) fsm
  have Dzero:D (b,t)=0:=by change ρ (F (b,t))=0;rw [f0,zr]
  have radial:fderiv ℝ D (b,t) (0,1)=1:=by
    change fderiv ℝ (ρ ∘ F) (b,t) (0,1)=1
    rw [fderiv_comp (b,t) (rh.differentiableAt (by simp)) (fsm.differentiableAt (by simp))]
    change fderiv ℝ ρ (F (b,t)) (fderiv ℝ F (b,t) (0,1))=1
    rw [df,f0,dρ]
  have toF:Tendsto F (𝓝 (b,t)) (𝓝 (e p)):=f0 ▸ fsm.continuousAt.tendsto
  have cs:∀ᶠ u in 𝓝 (b,t),C u∈e.source:=reg.continuousAt.eventually ((isOpen_extChartAt_source p).mem_nhds (nc.symm ▸ src))
  have real:∀ᶠ u in 𝓝 (b,t),u∈S₀ ↔ D u=0:=by
    filter_upwards [toF.eventually germ,cs] with u h su
    change ρ (e (C u))=0 ↔ e.symm (e (C u))∈range H.cut.inclusion at h
    rw [e.left_inv su] at h
    exact h.symm
  exact a_full_smooth_true_transverse_defining_equation_produces_the_exact_native_generator_time_as_a_smooth_germ_over_the_two_actual_screen_coordinates S₀ b t D Dreg Dzero (by rw [radial];norm_num) real
end
end EMClassification
#print axioms EMClassification.ClassificationInput.every_true_null_foliation_transverse_to_the_original_spacelike_cut_has_exactly_one_smooth_germ_of_generator_times_above_its_own_angular_coordinates
