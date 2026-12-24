import C30RSeatEndsOriginalHorizonHalfRoom
import C30RSeatEndsEnteredPhysicalExponential
import C30RSeatEndsStationaryMaterialGaussianRoom
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

/-- A written smooth sheet of the actual future horizon, its real null
time direction and normalized outward null yield the *physical* signed
half-room for its own native exponential. The given local inverse is the
one furnished by the original metric IVP, not an identified reference
orbit or a separately supplied radial sign. -/
theorem the_native_four_dimensional_Gaussian_room_of_an_actual_material_horizon_sheet_has_its_exact_open_positive_physical_DOC_half_and_real_derivative_isomorphism_at_the_axis
    (H:ClassificationInput (M:=M) (S:=S))(b:E→M)(N:(z:E)→TVec (b z))(x v:E):
    let p:=b x; let e:=extChartAt STModel p;let I:=𝓘(ℝ,E)
    let k:=mfderiv I STModel b x v
    let j:=fun z:ℝ×E=>H.actualExpBase (b z.2,z.1 • N z.2)
    let F:=e∘j
    ContMDiffAt I STModel ∞ b x→
    (∀ᶠ z in 𝓝 x,b z∈H.Hplus)→
    H.g p k k=0→H.g p k (H.timeDirection p)<0→H.g p k (N x)=1→
    H.g p (N x) (N x)=0→0<H.g p (N x) (H.timeDirection p)→
    ContDiffAt ℝ ∞ (fun z:E=>chartForward p (b z) (N z)) x→
    (∀ᶠ z:ℝ×E in 𝓝 (0,x),j z∈e.source)→
    (∃G:SpaceTimeModel→ℝ×E,G (e p)=(0,x) ∧ DifferentiableAt ℝ G (e p) ∧
       F∘G=ᶠ[𝓝 (e p)]id)→
    j (0,x)=p ∧ ContDiffAt ℝ ∞ F (0,x) ∧ Surjective (fderiv ℝ F (0,x)) ∧
      ∀ᶠ z:ℝ×E in 𝓝 (0,x),j z∈H.outside ↔ 0<z.1:=by
  intro p e I k j F bs honest kn future pair nn past ns src right
  let α:=fun t:ℝ=>x+t • v
  have a₀:α 0=x:=by simp [α]
  have ad:HasDerivAt α v 0:=by
    have d:HasDerivAt (fun t:ℝ=>t • v) ((1:ℝ) • v) 0:=(hasDerivAt_id' (0:ℝ)).smul_const v
    simpa only [α,one_smul] using d.const_add x
  have ma:MDifferentiableAt RModel I α 0:=mdifferentiableAt_iff_differentiableAt.mpr ad.differentiableAt
  have da:mfderiv RModel I α 0 (1:ℝ)=v:=by rw [mfderiv_eq_fderiv];exact ad.deriv
  have md:MDifferentiableAt I STModel b (α 0):=a₀.symm ▸ bs.mdifferentiableAt (by decide)
  have vel:velocity (b∘α) 0=k:=by
    change mfderiv RModel STModel (b∘α) 0 (1:ℝ)=_
    have chain:=mfderiv_comp_apply (f:=α) (g:=b) (0:ℝ) md ma (1:ℝ)
    have c:(mfderiv I STModel b (α 0)) (mfderiv RModel I α 0 (1:ℝ))=k:=by
      refine (congrArg (fun w:E=>mfderiv I STModel b (α 0) w) da).trans ?_
      change mfderiv I STModel b (α 0) v=mfderiv I STModel b x v
      rw [a₀]
    exact chain.trans c
  have near:Tendsto α (𝓝[>] (0:ℝ)) (𝓝 x):=a₀ ▸ ad.continuousAt.continuousWithinAt
  have ray:=the_actual_transverse_spacetime_exponential_itself_has_its_initial_physical_null_tangent_and_enters_the_original_positive_DOC H p honest.self_of_nhds (b∘α) (N x) k (congrArg b a₀) (md.comp 0 ma) (heq_of_eq vel) ((near.eventually honest).mono (fun _ h=>h.1)) nn kn pair past future
  have zero(y:E):j (0,y)=b y:=by
    let z:M×SpaceTimeModel:=(b y,N y)
    obtain ⟨δ,dp,band⟩:=H.the_true_maximal_affine_parameter_interval_from_every_original_spacetime_event_and_tangent_contains_a_genuine_two_sided_initial_interval_from_the_actual_metric_equation_without_an_affine_completeness_hypothesis (b y) (N y)
    have r:=H.the_actual_canonical_physical_exponential_at_any_attained_signed_scalar_multiple_of_the_original_initial_velocity_is_the_same_true_maximal_affine_phase_with_its_velocity_scaled_by_that_very_scalar z 0 (band ⟨neg_lt_zero.mpr dp,dp⟩)
    exact r.2.trans (congrArg Prod.fst (H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity z).2.2.1)
  have es:ContMDiffAt STModel STModel ∞ e p:=contMDiffAt_extChartAt' (mem_chart_source _ _)
  have written:ContDiffAt ℝ ∞ (e∘b) x:=contMDiffAt_iff_contDiffAt.mp (es.comp x bs)
  obtain ⟨cen,sm,_⟩:=H.the_genuine_zero_radius_differential_of_the_physical_single_sheet_clock_collar_is_its_actual_sheet_differential_plus_the_same_normalized_outward_null_column b N x p (mem_extChartAt_source _) bs.continuousAt written ns
  obtain ⟨G,g₀,gs,rInv⟩:=right
  have atG:DifferentiableAt ℝ F (G (e p)):=g₀.symm ▸ sm.differentiableAt (by simp)
  have d:fderiv ℝ (F∘G) (e p)=fderiv ℝ (id:SpaceTimeModel→SpaceTimeModel) (e p):=rInv.fderiv_eq
  rw [fderiv_comp _ atG gs,g₀,fderiv_id] at d
  have onto:Surjective (fderiv ℝ F (0,x)):=fun w=>⟨fderiv ℝ G (e p) w,DFunLike.congr_fun d w⟩
  have on₀:∀ᶠ z in 𝓝 x,j (0,z)∈H.HplusClosed:=honest.mono (fun z hz=> (zero z).symm ▸ hz.1)
  exact ⟨cen,sm,onto,the_original_visible_horizon_in_a_true_full_rank_material_chart_has_the_whole_positive_radius_half_germ_as_its_own_exterior H p honest.self_of_nhds j x cen on₀ ray.2.2.2 src sm onto⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_native_four_dimensional_Gaussian_room_of_an_actual_material_horizon_sheet_has_its_exact_open_positive_physical_DOC_half_and_real_derivative_isomorphism_at_the_axis
