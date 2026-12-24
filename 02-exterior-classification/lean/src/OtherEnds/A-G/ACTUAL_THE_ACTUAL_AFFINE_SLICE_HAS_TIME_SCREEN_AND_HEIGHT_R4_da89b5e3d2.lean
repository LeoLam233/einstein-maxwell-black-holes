import TOD6_OTHER_END_ACTUAL_THE_GENUINE_AFFINE_TIME_AND_HEIGHT_CHANGE_HAS_A_SINGLE_VALUED_RECONSTRUCTION_OF_EVERY_ORIGINAL_TUBE_PARAMETER_WITH_A_TRUE_C2_INVERSE_AND_REAL_VERTICAL_PRICE_R4
import TOD6_HORIZON_GENERATOR_ACTUAL_EXTERIOR_SLICE_EXACT_GERM_R3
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

theorem ClassificationInput.original_selected_infinite_affine_slice_has_the_exact_ambient_old_cut_germ_after_unique_original_parameter_reconstruction
    {B:Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (H:ClassificationInput (M:=M) (S:=S)) (x:H.cutInExterior) (κ:ℝ→ℝ) (hκ:ContDiff ℝ 1 κ)
    (Ψ:ℝ×(B×ℝ)→M) (rb rr:ℝ) (q:ℝ×(B×ℝ)) (hΨ:ContinuousAt Ψ q)
    (hr:‖q.2.1‖<rb ∧ 0<q.2.2 ∧ q.2.2<rr) (hmem:Ψ q∈Subtype.val '' H.actualExteriorSectionComponent x):
    let A:=horizonActualInfiniteAffineMap (B:=B) κ
    let J:=actualAffineOriginalParameterReconstruction (B:=B) κ
    ∀ᶠ z in 𝓝 (A q),z∈H.originalInfiniteAffineSlice x κ Ψ rb rr ↔ Ψ (J z)∈range H.cut.inclusion:=by
  let A:=horizonActualInfiniteAffineMap (B:=B) κ
  let J:=actualAffineOriginalParameterReconstruction (B:=B) κ
  obtain ⟨li,hJ⟩:=the_true_infinite_affine_reconstruction_has_one_global_left_inverse_and_local_right_inverse_with_actual_height_derivative (B:=B) κ hκ
  change (∀ t,J (A t)=t) at li
  obtain ⟨_,⟨a,ha,rfl⟩,hPoint⟩:=hmem
  obtain ⟨V,hVo,hp,hV⟩:=H.original_exterior_slice_component_exact_germ x a ha
  have cJ:ContinuousAt J (A q):=(hJ q).1.continuousAt
  have cJ':Tendsto J (𝓝 (A q)) (𝓝 (J (A q))):=cJ.tendsto
  rw [li q] at cJ'
  have near:=cJ' 
  have nV:∀ᶠ z in 𝓝 (A q),Ψ (J z)∈V:=near.eventually (hΨ.preimage_mem_nhds (hVo.mem_nhds (hPoint ▸ hp)))
  have o1:∀ᶠ y:ℝ×(B×ℝ) in 𝓝 q,‖y.2.1‖<rb:=continuousAt_snd.fst.norm.eventually_lt continuousAt_const hr.1
  have o2:∀ᶠ y:ℝ×(B×ℝ) in 𝓝 q,0<y.2.2:=continuousAt_const.eventually_lt continuousAt_snd.snd hr.2.1
  have o3:∀ᶠ y:ℝ×(B×ℝ) in 𝓝 q,y.2.2<rr:=continuousAt_snd.snd.eventually_lt continuousAt_const hr.2.2
  filter_upwards [nV,near.eventually o1,near.eventually o2,near.eventually o3,(hJ q).2.1] with z hz hb hl hu hright
  change z∈H.originalInfiniteAffineSlice x κ Ψ rb rr ↔ Ψ (J z)∈range H.cut.inclusion
  have eq:(Ψ (J z)∈Subtype.val '' H.actualExteriorSectionComponent x)=(Ψ (J z)∈range H.cut.inclusion):=hV hz
  rw [←eq]
  constructor
  · rintro ⟨t,ht,rfl⟩
    change Ψ (J (A t))∈Subtype.val '' H.actualExteriorSectionComponent x
    rw [li]
    exact ht.2.2.2
  · intro hs
    exact ⟨J z,⟨hb,hl,hu,hs⟩,hright⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_selected_infinite_affine_slice_has_the_exact_ambient_old_cut_germ_after_unique_original_parameter_reconstruction
