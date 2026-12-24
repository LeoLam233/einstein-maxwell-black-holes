import TOD6_HORIZON_ACTUAL_SEPARATED_ACTUAL_COMPLETION_HAUSDORFF_R9
import TOD6_HORIZON_ACTUAL_SEPARATED_CANONICAL_INTERIOR_HOMEOMORPH
import TOD4_S1_ACTUAL_COMPACT_NATIVE_OBSERVATION_LOCAL_READBACK_PRICE_R3

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [MeasurableSpace M] [BorelSpace M]

/-- When two actual inward motions reach the same interior point,
backward uniqueness on the original open exterior gives equality
of projected arcs on positive times. The genuine label topology
then fixes their initial labels as well, including at a double
corner where their physical projections alone would not suffice. -/
theorem ClassificationInput.actualS1_true_inward_flow_limits_recover_same_initial_original_label
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ a b : ℝ→L,ContinuousAt a 0→ContinuousAt b 0→
      (∀ᶠ t in 𝓝[>] (0:ℝ),(a t).point∈H.outside ∧ (a t).point=(b t).point)→
      a 0=b 0 := by
  intro L a b A B eq
  let _ : T2Space L := H.original_exterior_actual_separated_completion_is_Hausdorff
  let _ : NeBot (𝓝[>] (0:ℝ)) := inferInstance
  have same : a=ᶠ[𝓝[>] (0:ℝ)] b := by
    filter_upwards [eq] with t P
    have pB : (b t).point∈H.outside := P.2 ▸ P.1
    exact original_exterior_side_germs_eq_on_point_and_filter (a t) (b t) P.2
      ((original_exterior_interior_all_label_filters_are_actual_nhds H.outside _ P.1).trans
        ((congrArg nhds P.2).trans
          (original_exterior_interior_all_label_filters_are_actual_nhds H.outside _ pB).symm))
  exact tendsto_nhds_unique (A.tendsto.mono_left nhdsWithin_le_nhds)
    ((B.tendsto.mono_left nhdsWithin_le_nhds).congr' same.symm)

/-- Once the common-time inward motion enters D and the true
interior backward law applies, its restriction to the actual
compact separated carrier embeds that carrier as a closed copy
in the original exterior. -/
theorem ClassificationInput.actualS1_common_inward_time_embeds_the_true_separated_compact_carrier
    (H : ClassificationInput (M:=M) (S:=S)) :
    let L := OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∀ (K : Set L),IsCompact K→
    ∀ (Φ : ℝ→K→L) (s : ℝ)
      (_initial : ∀ x : K, Φ 0 x=x.val)
      (_A : ∀ x : K,ContinuousAt (fun t=>Φ t x) 0)
      (_P : ∀ x : K,∀ᶠ t in 𝓝[>] (0:ℝ),(Φ t x).point∈H.outside)
      (_U : ∀ x y : K,(Φ s x).point=(Φ s y).point→
        ∀ᶠ t in 𝓝[>] (0:ℝ),(Φ t x).point=(Φ t y).point)
      (endIn : ∀ x : K,(Φ s x).point∈H.outside)
      (_cont : Continuous (Φ s)),
    Topology.IsClosedEmbedding (fun x : K=>(⟨(Φ s x).point,endIn x⟩ : H.outside)) := by
  intro L K Kc Φ s initial A P U endIn cont
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp Kc
  let E := fun x : K=>(⟨(Φ s x).point,endIn x⟩ : H.outside)
  have Econt : Continuous E :=
    (OriginalExteriorSideGerm.point_continuous.comp cont).subtype_mk _
  apply Econt.isClosedEmbedding
  intro x y eq
  have h := H.actualS1_true_inward_flow_limits_recover_same_initial_original_label
    (fun t=>Φ t x) (fun t=>Φ t y) (A x) (A y) ((P x).and (U x y (congrArg Subtype.val eq)))
  exact Subtype.ext ((initial x).symm.trans (h.trans (initial y)))

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_true_inward_flow_limits_recover_same_initial_original_label
#print axioms EMClassification.ClassificationInput.actualS1_common_inward_time_embeds_the_true_separated_compact_carrier
