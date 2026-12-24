import C30RSeatEndsPhaseApi
import TOD6_HORIZON_GENERATOR_CANONICAL_ACTUAL_EXP_SMOOTH_R2
import TOD6_OTHER_END_ACTUAL_C30R_ON_EVERY_ATTAINED_SIGNED_AFFINE_PARAMETER_THE_ORIGINAL_MAXIMAL_GEODESIC_IS_THE_CANONICAL_TRUE_SPACETIME_EXPONENTIAL_OF_THE_SCALED_INITIAL_VECTOR_EVEN_ON_THE_NEGATIVE_SIDE_R3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The central germ and all three real columns of the *actual maximal
geodesic event*, even for a mark normalized by a position-dependent
observer. On an attained open phase neighborhood the real tangent at
radius zero is exactly the section derivative plus the radial null
column; no global completeness or focal-point assumption is needed. -/
theorem the_actual_material_null_sheet_event_is_smooth_at_its_original_zero_cut_with_the_true_section_columns_and_the_original_normalized_light_velocity_as_its_radial_column
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(L:E→M×SpaceTimeModel)(a:E)
    (inside:∀ᶠ y in 𝓝 a,(L y).1∈(extChartAt STModel p).source)
    (sm:ContDiffAt ℝ ∞ (fun y=>phaseIn p (L y)) a)
    (att:∀ᶠ w:ℝ×E in 𝓝 (0,a),w.1∈H.originalCenteredAffineDomain (L w.2)):
    let J:=fun w:ℝ×E=>(H.originalCenteredAffinePhase (L w.2) w.1).1
    let chart:=extChartAt STModel p
    ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ J (0,a) ∧
      ∀v:ℝ×E,fderiv ℝ (chart∘J) (0,a) v =
        fderiv ℝ (fun y=>chart (L y).1) a v.2 + v.1 • chartForward p (L a).1 (L a).2:=by
  intro J chart
  let V:=fun y=>phaseIn p (L y)
  let o:=chart (L a).1
  let z:ℝ×E:=(0,a)
  let B:=fun w:ℝ×E=>(V w.2).1
  let D:=fun w:ℝ×E=>w.1 • (V w.2).2
  let u:=fun w:ℝ×E=>(B w,D w)
  have at0:u z=(o,0):=Prod.ext rfl (zero_smul ℝ _)
  obtain ⟨A,all⟩:=actualChartIVP_exists_smooth H.g H.g_smooth H.lorentz p chart.target (isOpen_extChartAt_target p) (Subset.refl _) o (chart.map_source inside.self_of_nhds)
  have fit:u z∈A.domain:=by rw [at0];exact A.domain_mem
  have init:ContDiffAt ℝ ∞ V a:=sm
  have bk:ContDiffAt ℝ ∞ B z:=init.fst.comp (f:=Prod.snd) z contDiffAt_snd
  have vec:ContDiffAt ℝ ∞ (fun w:ℝ×E=>(V w.2).2) z:=init.snd.comp (f:=Prod.snd) z contDiffAt_snd
  have sp:ContDiffAt ℝ ∞ D z:=contDiffAt_fst.smul vec
  have uc:ContDiffAt ℝ ∞ u z:=bk.prodMk sp
  have act:∀ᶠ w:ℝ×E in 𝓝 z,J w=chart.symm (A.exp (u w)) ∧ chart (J w)=A.exp (u w):=by
    have src:∀ᶠ w:ℝ×E in 𝓝 z,(L w.2).1∈chart.source:=by
      have h:Tendsto (Prod.snd : ℝ×E→E) (𝓝 z) (𝓝 a):=continuous_snd.continuousAt.tendsto
      exact h.eventually inside
    filter_upwards [att,src,uc.continuousAt.eventually (A.domain_open.mem_nhds fit)] with w dom wi wu
    have eq:u w=phaseIn p (phaseScale w.1 (L w.2)):=Prod.ext rfl ((map_smul _ _ _).symm)
    have id:phaseOut p (u w)=phaseScale w.1 (L w.2):=by rw [eq];exact phaseOut_in p wi
    have vv:H.actualExpBase (phaseOut p (u w))=J w:=by
      rw [id];exact (H.the_actual_canonical_physical_exponential_at_any_attained_signed_scalar_multiple_of_the_original_initial_velocity_is_the_same_true_maximal_affine_phase_with_its_velocity_scaled_by_that_very_scalar (L w.2) w.1 dom).2
    exact ⟨vv.symm.trans (H.actualExpBase_eq_written_launch p A (Subset.refl _) wu),
      (congrArg chart vv.symm).trans (H.actualExpBase_in_same_written_chart p A (Subset.refl _) wu)⟩
  have ys:ContDiffAt ℝ ∞ (A.exp∘u) z:=(A.actual_exp_contDiffAt_infty all fit).comp z uc
  have yt:A.exp (u z)∈chart.target:=by
    rw [←A.unitArc_one fit];exact (A.unitArc_true fit 1 ⟨by norm_num,le_rfl⟩).1
  have smooth:ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ J z:=by
    have rev:ContMDiffAt STModel STModel ∞ chart.symm (A.exp (u z)):=
      (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds yt)
    exact (rev.comp z (contMDiffAt_iff_contDiffAt.mpr ys)).congr_of_eventuallyEq (act.mono fun _ h=>h.1)
  have be:fderiv ℝ B z=(fderiv ℝ (fun y=>chart (L y).1) a).comp (ContinuousLinearMap.snd ℝ ℝ E):=by
    exact ((init.fst.differentiableAt (by decide)).hasFDerivAt.comp z (hasFDerivAt_snd (𝕜:=ℝ) (p:=z))).fderiv
  have move:HasFDerivAt (A.exp∘u) (fderiv ℝ B z+fderiv ℝ D z) z:=
    A.exp_same_launch_hasFDerivAt (bk.differentiableAt (by decide)).hasFDerivAt (sp.differentiableAt (by decide)).hasFDerivAt rfl (zero_smul ℝ _)
  have wri:chart∘J=ᶠ[𝓝 z](A.exp∘u):=act.mono (fun _ h=>h.2)
  refine ⟨smooth,?_⟩
  intro v
  rw [wri.fderiv_eq,move.fderiv,ContinuousLinearMap.add_apply,be]
  let vector:=fun w:ℝ×E=>(V w.2).2
  have sd:HasFDerivAt D (z.1 • fderiv ℝ vector z + (ContinuousLinearMap.fst ℝ ℝ E).smulRight (vector z)) z:=
    (hasFDerivAt_fst (𝕜:=ℝ) (p:=z)).smul (vec.differentiableAt (by decide)).hasFDerivAt
  rw [sd.fderiv]
  simp [z,vector,V,phaseIn]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_material_null_sheet_event_is_smooth_at_its_original_zero_cut_with_the_true_section_columns_and_the_original_normalized_light_velocity_as_its_radial_column
