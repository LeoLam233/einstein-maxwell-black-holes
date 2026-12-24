import TOD6_OTHER_END_ACTUAL_NATIVE_KID_FRAME_METRIC_BLOCK
import TOD6_OTHER_END_ACTUAL_ARBITRARY_END_METRIC_ALL_SLOTS_R6
import TOD6_OTHER_END_ACTUAL_CUT_BILINEAR_UNIT_PRESSURE_PRICE_R3

open Set Filter Function
open scoped Topology Manifold Matrix ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- All actual far corner-pressure readouts use the same positive
spatial block, with its physical bilinear values on every pair. -/
theorem OriginalKIDEndContext.other_end_actual_native_block_symm_inv_and_metric_read
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x : SpaceModel, R < ‖x‖ →
      Q.actualOtherEndNativeFrameMetric x = otherEndNormalCutBlock (Q.endMetric x) ∧
      IsUnit (Q.endMetric x).det ∧
      (∀ i j, Q.endMetric x i j = Q.endMetric x j i) ∧
      (∀ u v, endMatrixPair (Q.endMetric x) u v =
        Q.raw.otherEndActualCutBilinear Q.selectedEnd x u v) := by
  obtain ⟨R₁,hR₁,hB⟩ := Q.actual_other_end_native_metric_is_original_cut_block
  obtain ⟨R₂,hR₂,hSup⟩ := Q.norm_original_far_selected_chart_supply
  let R := max R₁ R₂
  have hRQ : Q.R ≤ R := hR₁.trans (le_max_left _ _)
  refine ⟨R,Q.beyond_original_radius.le.trans hRQ,?_⟩
  intro x hx
  have h₁ : R₁ < ‖x‖ := (le_max_left R₁ R₂).trans_lt hx
  have h₂ : R₂ < ‖x‖ := (le_max_right R₁ R₂).trans_lt hx
  obtain ⟨_,hxo,_,_,hInv,_⟩ := hSup x h₂
  let p := Q.selectedEnd.ι x
  let J := mfderiv CutModel STModel Q.selectedEnd.ι x
  have hf : Q.selectedEnd.R₀ < ‖x‖ := Q.beyond_original_radius.trans (hRQ.trans_lt hx)
  have hs := Q.selectedEnd.smooth.contMDiffAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hf)
  have hSlots (i j : Ix3) : Q.endMetric x i j =
      Q.raw.g p (J (endUnitAxis i)) (J (endUnitAxis j)) :=
    endH_is_actual_pair Q.raw.g Q.selectedEnd.ι x hs i j
  refine ⟨hB x h₁,hInv x hxo,fun i j => (hSlots i j).trans
    ((actualMetric_symmetry Q.raw.g Q.raw.lorentz p _ _).trans (hSlots j i).symm),?_⟩
  intro u v
  have hh : Q.endMetric x =
    fun i j => Q.raw.g p (J (endUnitAxis i)) (J (endUnitAxis j)) :=
    funext fun i => funext fun j => hSlots i j
  rw [hh,Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric]
  let X : SpaceModel →L[ℝ] SpaceTimeModel := J
  let h : SpaceModel →L[ℝ] SpaceModel →L[ℝ] ℝ := (((Q.raw.g p).comp X).flip.comp X).flip
  exact endMatrixPair_read h u v

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_native_block_symm_inv_and_metric_read