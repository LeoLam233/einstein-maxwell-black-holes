import TOD6_OTHER_END_ACTUAL_THE_SMOOTH_DEFINING_FUNCTION_OF_THE_ORIGINAL_SPACELIKE_CUT_NORMALIZED_ON_ITS_CHOSEN_PHYSICAL_NULL_HAS_POSITIVE_TRUE_METRIC_ON_EVERY_NONZERO_VECTOR_OF_ITS_WHOLE_KERNEL
import TOD6_OTHER_END_ACTUAL_EVERY_EXACT_C2_HEIGHT_GERM_OF_THE_SAME_ORIGINAL_AFFINE_SLICE_HAS_ITS_ACTUAL_GRAPH_TANGENT_IN_THE_KERNEL_OF_THE_SAME_PHYSICAL_DEFINING_FUNCTION
import TOD6_OTHER_END_ACTUAL_THE_INVERSE_GENUINE_AFFINE_TUBE_PARAMETERS_SEND_THE_TRUE_HEIGHT_GRAPH_DIRECTION_TO_ITS_ORIGINAL_TIME_SPEED_SCREEN_SPEED_AND_LONGITUDINAL_HEIGHT_DERIVATIVE_R4
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_AFFINE_SLICE_HAS_EXACTLY_THE_ORIGINAL_SPACELIKE_CUT_MEMBERSHIP_GERM_AFTER_RECONSTRUCTING_THE_SAME_ORIGINAL_TIME_SCREEN_AND_HEIGHT_R4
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

theorem ClassificationInput.every_actual_selected_affine_slice_height_germ_has_strictly_spacelike_original_reconstructed_tangent_for_the_same_g_and_cut
    {B:Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (H:ClassificationInput (M:=M) (S:=S)) (x:H.cutInExterior) (κ:ℝ→ℝ) (hκ:ContDiff ℝ 1 κ)
    (Ψ:ℝ×(B×ℝ)→M) (rb rr:ℝ) (q:ℝ×(B×ℝ)) (hΨ:ContinuousAt Ψ q)
    (hr:‖q.2.1‖<rb ∧ 0<q.2.2 ∧ q.2.2<rr) (hmem:Ψ q∈Subtype.val '' H.actualExteriorSectionComponent x)
    (y:S) (hY:Ψ q=H.cut.inclusion y)
    (hd:ContDiffAt ℝ (1+1) ((extChartAt STModel (H.cut.inclusion y)) ∘ Ψ) q)
    (hI:Injective (fderiv ℝ ((extChartAt STModel (H.cut.inclusion y)) ∘ Ψ) q))
    (v:SpaceTimeModel)
    (hne:v≠0) (hnull:let p:=H.cut.inclusion y;chartB (coordTensor H.g p) (extChartAt STModel p p) v v=0)
    (T:HorizonActualSliceHeightGerm (H.originalInfiniteAffineSlice x κ Ψ rb rr) (horizonActualInfiniteAffineMap (B:=B) κ q)) (e:B):
    let p:=H.cut.inclusion y
    let d:=extChartAt STModel p
    let A:=horizonActualInfiniteAffineMap (B:=B) κ
    let z:=A q
    let P:=horizonGeneratorAffineFactor κ q.1
    let speed:=(horizonGraphHeightVector e T.h z).2
    let V:=fderiv ℝ (d ∘ Ψ) q (1/P,((-z.2) • e,P*speed+κ q.1*z.2))
    0<chartB (coordTensor H.g p) (d p) V V:=by
  let p:=H.cut.inclusion y
  let d:=extChartAt STModel p
  let F:=d ∘ Ψ
  let A:=horizonActualInfiniteAffineMap (B:=B) κ
  let J:=actualAffineOriginalParameterReconstruction (B:=B) κ
  let z:=A q
  let P:=horizonGeneratorAffineFactor κ q.1
  let S₀:=H.originalInfiniteAffineSlice x κ Ψ rb rr
  let b:=(-z.2) • e
  let speed:=(horizonGraphHeightVector e T.h z).2
  let v₀:ℝ×(B×ℝ):=(1/P,(b,P*speed+κ q.1*z.2))
  let V:=fderiv ℝ F q v₀
  obtain ⟨li,hJ⟩:=the_true_infinite_affine_reconstruction_has_one_global_left_inverse_and_local_right_inverse_with_actual_height_derivative (B:=B) κ hκ
  obtain ⟨ρ,_,hC,_,hOld,hK⟩:=H.other_end_actual_original_spacelike_cut_has_an_exact_normalized_defining_covector_whose_entire_nonzero_kernel_is_spacelike y v hne hnull
  have hj:J z=q:=li q
  have ff:F q=d p:=congrArg d hY
  have jj:ContDiffAt ℝ (1+1) J z:=(hJ q).1
  have fC:ContDiffAt ℝ (1+1) F (J z):=hj.symm ▸ hd
  have hα:F (J z)=d p:=(congrArg F hj).trans ff
  have cρ:ContDiffAt ℝ (1+1) ρ (F (J z)):=hα.symm ▸ (hC.of_le (by simp))
  let R:=ρ ∘ F ∘ J
  have cR:ContDiffAt ℝ (1+1) R z:=cρ.comp z (fC.comp z jj)
  have toQ:Tendsto J (𝓝 z) (𝓝 q):=hj ▸ jj.continuousAt.tendsto
  have phys:Ψ q=p:=hY
  have toP:Tendsto (Ψ ∘ J) (𝓝 z) (𝓝 (Ψ q)):=hΨ.tendsto.comp toQ
  rw [phys] at toP
  have toF:Tendsto (F ∘ J) (𝓝 z) (𝓝 (d p)):=hα ▸ (fC.comp z jj).continuousAt.tendsto
  have hpD:p∈d.source:=mem_extChartAt_source p
  have hR:∀ᶠ w in 𝓝 z,w∈S₀ → R w=0:=by
    filter_upwards [H.original_selected_infinite_affine_slice_has_the_exact_ambient_old_cut_germ_after_unique_original_parameter_reconstruction
      x κ hκ Ψ rb rr q hΨ hr hmem,toF.eventually hOld,toP.eventually ((isOpen_extChartAt_source p).mem_nhds hpD)] with w hm he hs
    change (ρ (d (Ψ (J w)))=0 ↔ d.symm (d (Ψ (J w)))∈range H.cut.inclusion) at he
    change Ψ (J w)∈d.source at hs
    rw [d.left_inv hs] at he
    exact fun hw=>he.mpr (hm.mp hw)
  have hz:z∈S₀:=⟨q,⟨hr.1,hr.2.1,hr.2.2,hmem⟩,rfl⟩
  have annih:=every_actual_C2_slice_height_germ_has_its_genuine_graph_differential_in_the_kernel_of_each_exact_same_slice_defining_scalar
    S₀ z hz T R (cR.differentiableAt (by norm_num)) hR ((1,b):ℝ×B)
  change fderiv ℝ (ρ ∘ (F ∘ J)) z ((1,b),speed)=0 at annih
  rw [fderiv_comp z (cρ.differentiableAt (by norm_num)) ((fC.comp z jj).differentiableAt (by norm_num)),
    fderiv_comp z (fC.differentiableAt (by norm_num)) (jj.differentiableAt (by norm_num))] at annih
  change fderiv ℝ ρ (F (J z)) (fderiv ℝ F (J z) (fderiv ℝ J z ((1,b),speed)))=0 at annih
  have hrJ:fderiv ℝ J z ((1,b),speed)=v₀:=the_true_affine_reconstruction_reads_the_complete_original_graph_tangent_on_its_time_screen_and_height_columns κ hκ q b speed
  rw [hrJ,hα,hj] at annih
  have vne:v₀≠0:=by intro h;exact (one_div_ne_zero (horizon_generator_affine_factor_positive κ q.1).ne') (congrArg Prod.fst h)
  have vne':V≠0:=by intro h;apply vne;exact hI (h.trans (map_zero _).symm)
  exact hK V vne' annih
end
end EMClassification
#print axioms EMClassification.ClassificationInput.every_actual_selected_affine_slice_height_germ_has_strictly_spacelike_original_reconstructed_tangent_for_the_same_g_and_cut
