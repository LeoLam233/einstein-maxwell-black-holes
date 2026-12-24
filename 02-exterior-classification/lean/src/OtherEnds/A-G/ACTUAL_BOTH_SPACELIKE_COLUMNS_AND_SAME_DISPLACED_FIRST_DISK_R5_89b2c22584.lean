import TOD6_OTHER_END_ACTUAL_THE_FIRST_EXPONENTIAL_DISK_CURVE_AND_ITS_PARALLEL_RADIAL_GENERATOR_RESTART_AT_THE_IDENTICAL_PHYSICAL_MARKED_STATE_FOR_EVERY_LAUNCH_WITH_ONE_TIME_GERM
import TOD6_OTHER_END_ACTUAL_AT_EVERY_DISPLACED_FIRST_DISK_POINT_THE_ZERO_HEIGHT_SECOND_EXPONENTIAL_HAS_THE_TRUE_CANONICAL_TRANSVERSE_HEIGHT_COLUMN_AND_THE_TIME_COLUMN_OF_THAT_SAME_FIRST_DISK_R4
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


theorem ClassificationInput.other_end_actual_on_the_whole_zero_height_screen_the_true_two_stage_map_owns_exactly_the_spatial_and_temporal_columns_of_its_own_first_disk
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (L W:(q:M)→TVec q)
    (E:Fin 2→ℝ→SpaceTimeModel) (a:ℝ×ℝ) (s:ℝ) :
    let Ψ:=H.originalMarkedOrbitTube γ L W E
    let q:OriginalGeneratorTubeParameters:=(0,(a,s))
    let B:=H.originalMarkedOrbitDisk γ E
    let A:=mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ q
    MDifferentiableAt 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ q →
      Ψ q=B a s ∧ (∀ v:ℝ×ℝ,(show SpaceTimeModel from A (0,(v,0)))=mfderiv 𝓘(ℝ,ℝ×ℝ) STModel (fun w:ℝ×ℝ => B w s) a v) ∧
        (show SpaceTimeModel from A (0,(0,1)))=velocity (B a) s := by
  dsimp only
  intro hF
  let Ψ:=H.originalMarkedOrbitTube γ L W E
  let q:OriginalGeneratorTubeParameters:=(0,(a,s))
  let B:=H.originalMarkedOrbitDisk γ E
  let I:=fun w:ℝ×ℝ => ((0:ℝ),(w,s))
  let J:=fun t:ℝ => ((0:ℝ),(a,t))
  have h0(w:ℝ×ℝ)(t:ℝ):Ψ (0,(w,t))=B w t:=
    H.original_marked_orbit_tube_at_zero_height_is_always_its_actual_first_exponential_disk γ L W E w t
  let inc:(ℝ×ℝ)→L[ℝ]OriginalGeneratorTubeParameters:=(0:(ℝ×ℝ)→L[ℝ]ℝ).prod ((ContinuousLinearMap.id ℝ (ℝ×ℝ)).prod (0:(ℝ×ℝ)→L[ℝ]ℝ))
  have hI:HasFDerivAt I inc a:=(hasFDerivAt_const (𝕜:=ℝ) (c:=(0:ℝ)) (x:=a)).prodMk ((hasFDerivAt_id a).prodMk (hasFDerivAt_const (c:=s) (x:=a)))
  have hJ:HasDerivAt J (0,(0,1)) s :=(hasDerivAt_const s (0:ℝ)).prodMk ((hasDerivAt_const s a).prodMk (hasDerivAt_id' s))
  have hi:MDifferentiableAt 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,OriginalGeneratorTubeParameters) I a:=mdifferentiableAt_iff_differentiableAt.mpr hI.differentiableAt
  have hj:MDifferentiableAt RModel 𝓘(ℝ,OriginalGeneratorTubeParameters) J s:=mdifferentiableAt_iff_differentiableAt.mpr hJ.differentiableAt
  have hiEq:(fun w:ℝ×ℝ => B w s)=Ψ ∘ I:=funext (fun w => (h0 w s).symm)
  have hjEq:B a=Ψ ∘ J:=funext (fun t => (h0 a t).symm)
  refine ⟨h0 a s,?_,?_⟩
  · intro v
    rw [hiEq,mfderiv_comp a hF hi,mfderiv_eq_fderiv,hI.fderiv]
    rfl
  · change _=mfderiv RModel STModel (B a) s (1:ℝ)
    rw [hjEq,mfderiv_comp s hF hj,mfderiv_eq_fderiv,hJ.hasFDerivAt.fderiv]
    change (mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ q) (0,(0,1))=(mfderiv 𝓘(ℝ,OriginalGeneratorTubeParameters) STModel Ψ q) ((1:ℝ) • ((0,(0,1)):OriginalGeneratorTubeParameters))
    rw [one_smul]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_on_the_whole_zero_height_screen_the_true_two_stage_map_owns_exactly_the_spatial_and_temporal_columns_of_its_own_first_disk
