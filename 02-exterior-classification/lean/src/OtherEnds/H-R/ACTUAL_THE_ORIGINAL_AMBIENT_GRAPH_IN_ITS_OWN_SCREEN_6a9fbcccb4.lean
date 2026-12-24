import TOD6_OTHER_END_ACTUAL_A_GENUINE_SMOOTH_NORMALIZED_CUT_EQUATION_OWNING_ITS_TRUE_NONZERO_VERTICAL_DERIVATIVE_GIVES_THE_EXACT_FULLY_SMOOTH_SCREEN_HEIGHT_GERM_OF_THE_SAME_PHYSICAL_SECTION
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SMOOTHED_FINITE_FACE_OWNS_ITS_AMBIENT_DEFINING_FUNCTION_AND_POSITIVE_NULL_DIFFERENTIAL_R2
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

theorem ClassificationInput.a_true_ambient_finite_section_with_its_spacelike_differential_kernel_cuts_the_actual_nonzero_null_coordinate_curves_in_one_smooth_native_clock_graph
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (H:ClassificationInput (M:=M) (S:=S))
    (C:E×ℝ→M)(a:E)(t:ℝ)(reg:ContMDiffAt 𝓘(ℝ,E×ℝ) STModel ∞ C (a,t)) (K:Set M) (ρ:M→ℝ)
    (rs:ContMDiffAt STModel RModel ∞ ρ (C (a,t)))(hit:ρ (C (a,t))=0)
    (real:∀ᶠ x in 𝓝 (C (a,t)),ρ x=0↔x∈K)
    (sp:∀v:TVec (C (a,t)),v≠0→mfderiv STModel RModel ρ (C (a,t)) v=0→0<H.g (C (a,t)) v v)
    (null:let w:=mfderiv 𝓘(ℝ,E×ℝ) STModel C (a,t) (0,1);w≠0 ∧ H.g (C (a,t)) w w=0):
    ∃b:E→ℝ,b a=t ∧ ContDiffAt ℝ ∞ b a ∧ (∀ᶠ z in 𝓝 (a,t),C z∈K ↔ z.2=b z.1):=by
  let I:=𝓘(ℝ,E×ℝ)
  let F:=ρ ∘ C
  have sm:ContDiffAt ℝ ∞ F (a,t):=contMDiffAt_iff_contDiffAt.mp (rs.comp (a,t) reg)
  have der:fderiv ℝ F (a,t) (0,1)=mfderiv STModel RModel ρ (C (a,t)) (mfderiv I STModel C (a,t) (0,1)):=by
    change fderiv ℝ (ρ ∘ C) (a,t) (0,1)=_
    rw [←mfderiv_eq_fderiv,mfderiv_comp (a,t) (rs.mdifferentiableAt (by simp)) (reg.mdifferentiableAt (by simp))]
    rfl
  have nz:fderiv ℝ F (a,t) (0,1)≠0:=by
    intro eq
    have pos:=sp _ null.1 (der.symm.trans eq)
    exact (ne_of_gt pos) null.2
  have solv:∀ᶠ z in 𝓝 (a,t),z∈C ⁻¹' K ↔ F z=0:=(reg.continuousAt.tendsto.eventually real).mono (fun _ h=>h.symm)
  exact a_full_smooth_true_transverse_defining_equation_produces_the_exact_native_generator_time_as_a_smooth_germ_over_the_two_actual_screen_coordinates (C ⁻¹' K) a t F sm hit nz solv
end
end EMClassification
#print axioms EMClassification.ClassificationInput.a_true_ambient_finite_section_with_its_spacelike_differential_kernel_cuts_the_actual_nonzero_null_coordinate_curves_in_one_smooth_native_clock_graph
