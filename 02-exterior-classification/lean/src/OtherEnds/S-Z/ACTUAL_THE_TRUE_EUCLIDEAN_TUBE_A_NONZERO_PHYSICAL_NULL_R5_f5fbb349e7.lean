import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_AFFINE_SLICE_HAS_EXACTLY_THE_ORIGINAL_SPACELIKE_CUT_MEMBERSHIP_GERM_AFTER_RECONSTRUCTING_THE_SAME_ORIGINAL_TIME_SCREEN_AND_HEIGHT_R4
import TOD6_OTHER_END_ACTUAL_AN_EXACT_PHYSICAL_CUT_MEMBERSHIP_GERM_AND_ITS_OWN_NONZERO_VERTICAL_DEFINING_DERIVATIVE_PRODUCE_THE_ACTUAL_TWICE_DIFFERENTIABLE_HEIGHT_GERM_OF_THE_SAME_SLICE_R3
import TOD6_OTHER_END_ACTUAL_AT_EVERY_ACTUAL_ORIGINAL_CUT_POINT_THE_SAME_EMBEDDED_SPACELIKE_CUT_HAS_A_SMOOTH_EXACT_DEFINING_FUNCTION_NORMALIZED_ON_ANY_CHOSEN_NONZERO_PHYSICAL_NULL_COLUMN_R2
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

theorem ClassificationInput.original_selected_true_null_tube_constructs_its_actual_affine_slice_height_germ_from_the_original_spacelike_cut_itself
    {B:Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (H:ClassificationInput (M:=M) (S:=S)) (x:H.cutInExterior) (κ:ℝ→ℝ) (hκ:ContDiff ℝ 1 κ)
    (Ψ:ℝ×(B×ℝ)→M) (rb rr:ℝ) (q:ℝ×(B×ℝ)) (hΨ:ContinuousAt Ψ q)
    (hr:‖q.2.1‖<rb ∧ 0<q.2.2 ∧ q.2.2<rr) (hmem:Ψ q∈Subtype.val '' H.actualExteriorSectionComponent x)
    (y:S) (hY:Ψ q=H.cut.inclusion y)
    (hd:ContDiffAt ℝ (1+1) ((extChartAt STModel (H.cut.inclusion y)) ∘ Ψ) q)
    (v:SpaceTimeModel) (hv:fderiv ℝ ((extChartAt STModel (H.cut.inclusion y)) ∘ Ψ) q (0,(0,1))=v)
    (hne:v≠0) (hnull:let p:=H.cut.inclusion y;chartB (coordTensor H.g p) (extChartAt STModel p p) v v=0):
    Nonempty (HorizonActualSliceHeightGerm (H.originalInfiniteAffineSlice x κ Ψ rb rr) (horizonActualInfiniteAffineMap (B:=B) κ q)):=by
  let p:=H.cut.inclusion y
  let d:=extChartAt STModel p
  let F:=d ∘ Ψ
  let A:=horizonActualInfiniteAffineMap (B:=B) κ
  let J:=actualAffineOriginalParameterReconstruction (B:=B) κ
  let z:=A q
  let P:=horizonGeneratorAffineFactor κ q.1
  let S₀:=H.originalInfiniteAffineSlice x κ Ψ rb rr
  obtain ⟨li,hJ⟩:=the_true_infinite_affine_reconstruction_has_one_global_left_inverse_and_local_right_inverse_with_actual_height_derivative (B:=B) κ hκ
  have hpD:p∈d.source:=mem_extChartAt_source p
  obtain ⟨ρ,h0,hC,hn,hOld⟩:=H.other_end_actual_any_true_null_ray_at_an_original_spacelike_cut_point_normalizes_an_exact_smooth_defining_germ_for_that_same_cut y v hne hnull
  have hj:J z=q:=li q
  have ff:F q=d p:=congrArg d hY
  have jj:ContDiffAt ℝ (1+1) J z:=(hJ q).1
  have fC:ContDiffAt ℝ (1+1) F (J z):=hj.symm ▸ hd
  have hα:F (J z)=d p:=(congrArg F hj).trans ff
  have cρ:ContDiffAt ℝ (1+1) ρ (F (J z)):=hα.symm ▸ (hC.of_le (by simp))
  let R:=ρ ∘ F ∘ J
  have cR:ContDiffAt ℝ (1+1) R z:=cρ.comp z (fC.comp z jj)
  have R0:R z=0:=by change ρ (F (J z))=0;rw [hα,h0]
  have radJ:fderiv ℝ J z (0,1)=P • ((0,(0,1)):ℝ×(B×ℝ)):=by
    rw [(hJ q).2.2]
    simp [P]
  have radF:fderiv ℝ F (J z) (0,(0,1))=v:=hj.symm ▸ hv
  have Rrad:fderiv ℝ R z (0,1)=P:=by
    change fderiv ℝ (ρ ∘ (F ∘ J)) z (0,1)=P
    rw [fderiv_comp z (cρ.differentiableAt (by norm_num)) ((fC.comp z jj).differentiableAt (by norm_num)),
      fderiv_comp z (fC.differentiableAt (by norm_num)) (jj.differentiableAt (by norm_num))]
    change fderiv ℝ ρ (F (J z)) (fderiv ℝ F (J z) (fderiv ℝ J z (0,1)))=P
    rw [radJ,map_smul,radF,map_smul,hα,hn,smul_eq_mul,mul_one]
  have toQ:Tendsto J (𝓝 z) (𝓝 q):=hj ▸ jj.continuousAt.tendsto
  have phys:Ψ q=p:=hY
  have toP:Tendsto (Ψ ∘ J) (𝓝 z) (𝓝 (Ψ q)):=hΨ.tendsto.comp toQ
  rw [phys] at toP
  have toF:Tendsto (F ∘ J) (𝓝 z) (𝓝 (d p)):=hα ▸ (fC.comp z jj).continuousAt.tendsto
  have hR:∀ᶠ w in 𝓝 z,w∈S₀ ↔ R w=0:=by
    filter_upwards [H.original_selected_infinite_affine_slice_has_the_exact_ambient_old_cut_germ_after_unique_original_parameter_reconstruction
      x κ hκ Ψ rb rr q hΨ hr hmem,toF.eventually hOld,toP.eventually ((isOpen_extChartAt_source p).mem_nhds hpD)] with w hm he hs
    change (ρ (d (Ψ (J w)))=0 ↔ d.symm (d (Ψ (J w)))∈range H.cut.inclusion) at he
    change Ψ (J w)∈d.source at hs
    rw [d.left_inv hs] at he
    exact hm.trans he.symm
  exact actual_original_scalar_null_transversality_constructs_the_twice_differentiable_height_germ_of_the_exact_physical_slice S₀ z.1 z.2 R cR R0
    (by rw [Rrad];exact (horizon_generator_affine_factor_positive κ q.1).ne') hR
end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_selected_true_null_tube_constructs_its_actual_affine_slice_height_germ_from_the_original_spacelike_cut_itself
