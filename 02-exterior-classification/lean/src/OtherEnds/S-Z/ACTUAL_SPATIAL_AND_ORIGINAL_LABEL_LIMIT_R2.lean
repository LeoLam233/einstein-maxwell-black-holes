import TOD6_OTHER_END_ACTUAL_SPATIAL_PATH_LIMIT_R3
import TOD6_OTHER_END_ACTUAL_PHYSICAL_CLOSED_ANNULUS_COMPACT_R2
import TOD6_OTHER_END_ACTUAL_ORIGINAL_TWO_LABEL_LIFT_LIMIT_R2
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- A uniformly Lipschitz spatial trace of the actual labeled lift
has a limit in the same original end chart, and the whole lift has one
actual limiting label. No choice of a common chart radius is needed. -/
theorem ClassificationInput.other_end_actual_physical_path_stops_at_one_original_annulus_label
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (r R a b L : ℝ) (hr : E.R₀ < r) (hab : a < b) (hL : 0 ≤ L)
    (F : ℝ → OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (G : ℝ → SpaceModel) (hF : ContinuousOn F (Ioo a b))
    (hSpeed : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, dist (G s) (G t) ≤ L*dist s t)
    (hRead : ∀ s ∈ Ioo a b, (F s).point = E.ι (G s))
    (hAnn : ∀ᶠ s in 𝓝[<] b, r ≤ ‖G s‖ ∧ ‖G s‖ ≤ R) :
    ∃ x q, (r ≤ ‖x‖ ∧ ‖x‖ ≤ R) ∧ q.point = E.ι x ∧
      Tendsto G (𝓝[<] b) (𝓝 x) ∧ Tendsto F (𝓝[<] b) (𝓝 q) := by
  let _ := H.hausdorff
  let _ := H.original_exterior_actual_separated_completion_is_Hausdorff
  obtain ⟨x,hX⟩ := other_end_actual_spatial_lift_has_limit_from_uniform_speed a b L hab hL G hSpeed
  let K : Set SpaceModel := {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ R}
  have hK : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hx : x ∈ K := hK.mem_of_tendsto hX hAnn
  have he : E.R₀ < ‖x‖ := hr.trans_le hx.1
  have hO : IsOpen {x : SpaceModel | E.R₀ < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hI : ContinuousAt E.ι x := E.smooth.continuousOn.continuousAt (hO.mem_nhds he)
  have hDom : Ioo a b ∈ 𝓝[<] b := by
    change Ioi a ∩ Iio b ∈ 𝓝[<] b
    exact inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hab)) self_mem_nhdsWithin
  have hBase : Tendsto (fun t => (F t).point) (𝓝[<] b) (𝓝 (E.ι x)) := by
    refine (hI.tendsto.comp hX).congr' ?_
    exact (show ∀ᶠ t in 𝓝[<] b, t ∈ Ioo a b from hDom).mono fun t ht => (hRead t ht).symm
  have hCl : E.ι x ∈ closure H.outside :=
    isClosed_closure.mem_of_tendsto hBase (Eventually.of_forall
      (fun t => original_actual_side_germ_base_point_in_exterior_closure H.outside (F t)))
  obtain ⟨B⟩ := H.original_exterior_actual_local_branch_pair_at_all_closure hCl
  let W : Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)) :=
    {q | q.point ∈ E.ι '' K}
  have hWm : ∀ᶠ t in 𝓝[<] b, F t ∈ W := by
    filter_upwards [hAnn,hDom] with t ht hD
    exact ⟨G t,ht,(hRead t hD).symm⟩
  obtain ⟨q,_,hq,hl⟩ := other_end_actual_compact_tail_converges_to_one_original_labeled_point
    H.outside (𝓝[<] b) F W (H.other_end_actual_original_labels_over_closed_annulus_compact E r R hr)
    hWm (other_end_continuous_incoming_path_has_connected_tail_refinements a b hab F hF)
    (E.ι x) B hBase
  exact ⟨x,q,hx,hq,hX,hl⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_physical_path_stops_at_one_original_annulus_label