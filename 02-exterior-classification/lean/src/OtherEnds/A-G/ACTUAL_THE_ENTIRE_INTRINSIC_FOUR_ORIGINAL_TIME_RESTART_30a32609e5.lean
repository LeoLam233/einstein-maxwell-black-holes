import TOD6_OTHER_END_ACTUAL_SINGLE_ORIGINAL_TIME_REGISTRATION_OF_THE_ENTIRE_PHYSICAL_TUBE_GERM_PRESERVES_ITS_CHART_SOURCE_C2_AND_ALL_FOUR_FRECHET_COLUMNS_AT_EVERY_DISPLACEMENT_R2
import TOD6_OTHER_END_ACTUAL_IN_ANY_GENUINE_ORIGINAL_CHART_ROOM_THE_ACTUAL_PULLBACK_METRIC_ON_TWO_TUBE_COLUMNS_EQUALS_THE_SAME_INTRINSIC_SPACETIME_METRIC_ON_THE_TWO_PHYSICAL_MANIFOLD_DERIVATIVES
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 7000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


theorem ClassificationInput.other_end_actual_registration_at_the_same_original_mark_preserves_every_intrinsic_pair_of_physical_tube_columns
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (F G:OriginalGeneratorTubeParameters→M)
    (s r:ℝ) (b:ℝ×ℝ) (u v:OriginalGeneratorTubeParameters)
    (h:∀ᶠ t in 𝓝 (0:ℝ),∀ (a:ℝ) (w:ℝ×ℝ),F (a,(w,s+t))=G (a,(w,t))) :
    let e:=extChartAt STModel p
    let x:OriginalGeneratorTubeParameters:=(r,(b,s))
    let y:OriginalGeneratorTubeParameters:=(r,(b,0))
    (∀ᶠ z in 𝓝 y,G z∈e.source) → ContDiffAt ℝ (1+1) (e ∘ G) y →
      H.g (F x) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel F x u) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel F x v)=
      H.g (G y) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel G y u) (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel G y v) := by
  dsimp only
  intro hs hc
  let e:=extChartAt STModel p
  let x:OriginalGeneratorTubeParameters:=(r,(b,s))
  let y:OriginalGeneratorTubeParameters:=(r,(b,0))
  have hp:F x=G y:=by simpa only [x,y,add_zero] using h.self_of_nhds r b
  obtain ⟨hs',hc',hd⟩:=horizon_actual_original_time_rebase_of_one_whole_physical_tube_germ_preserves_written_source_and_jacobian F G e e.source s r b h hs hc
  have hA:=H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives p F x u v hs' (hc'.differentiableAt (by norm_num))
  have hB:=H.other_end_actual_written_metric_of_any_two_tube_columns_is_the_intrinsic_same_spacetime_metric_on_the_genuine_manifold_derivatives p G y u v hs (hc.differentiableAt (by norm_num))
  refine hA.2.symm.trans (Eq.trans ?_ hB.2)
  change chartB (coordTensor H.g p) (e (F x)) (fderiv ℝ (e ∘ F) x u) (fderiv ℝ (e ∘ F) x v)=chartB (coordTensor H.g p) (e (G y)) (fderiv ℝ (e ∘ G) y u) (fderiv ℝ (e ∘ G) y v)
  rw [hp,hd]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_registration_at_the_same_original_mark_preserves_every_intrinsic_pair_of_physical_tube_columns
