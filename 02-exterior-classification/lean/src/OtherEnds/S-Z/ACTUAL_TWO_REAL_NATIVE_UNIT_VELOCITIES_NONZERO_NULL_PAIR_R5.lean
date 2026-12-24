import TOD6_OTHER_END_ACTUAL_NATIVE_NORMALIZED_TWO_NULLS_POSITIVE_SCREEN_R3
import TOD6_OTHER_END_ACTUAL_NATIVE_NORMAL_SPATIAL_EQUIV
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

/-- Two distinct unit velocities in the same actual tail's initial-cut
metric give two future-normalized nulls with strictly negative mutual
pairing. This uses the true positive spatial metric in the same H. -/
theorem other_end_actual_two_distinct_true_native_velocities_give_nonzero_null_pair
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) :
    ∃ R ≥ E.R₀, ∀ x v w : SpaceModel, R < ‖x‖ → v ≠ w →
      let p := E.ι x
      let J := mfderiv CutModel STModel E.ι x
      let n := E.normal x
      let k := n+J v
      let l := n+J w
      H.g p (J v) (J v) = 1 → H.g p (J w) (J w) = 1 →
      H.g p k k = 0 ∧ H.g p l l = 0 ∧ H.g p k l < 0 := by
  obtain ⟨R,hR,hG⟩ := H.other_end_arbitrary_metricFloor E
  refine ⟨R,hR,?_⟩
  intro x v w hx hne p J n k l hv hw
  let B : TVec p →ₗ[ℝ] TVec p →ₗ[ℝ] ℝ := {
    toFun := fun u => (H.g p u).toLinearMap
    map_add' := by intro u v; ext w; exact congrArg (fun q : TVec p →L[ℝ] ℝ => q w) (map_add (H.g p) u v)
    map_smul' := by intro a u; ext w; exact congrArg (fun q : TVec p →L[ℝ] ℝ => q w) (map_smul (H.g p) a u) }
  let h : SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ := (B.compl₂ J.toLinearMap).comp J.toLinearMap
  have hN := E.normal_actual x (hR.trans_lt hx)
  have hJ (u t : SpaceModel) : B (J u) (J t) = h u t := rfl
  have hBs (u t : TVec p) : B u t = B t u := actualMetric_symmetry H.g H.lorentz p u t
  have hR' (u : SpaceModel) : B (J u) n = 0 := (hBs _ _).trans (hN.2.2 u)
  have hPos (u : SpaceModel) (hu : u ≠ 0) : 0 < h u u :=
    (show (0:ℝ) < (1/2)*‖u‖^2 by positivity).trans_le (hG x hx u)
  have hDim : Module.finrank ℝ (ℝ × SpaceModel) = Module.finrank ℝ (TVec p) := by
    change Module.finrank ℝ (ℝ × SpaceModel) = Module.finrank ℝ SpaceTimeModel
    simp [SpaceModel,SpaceTimeModel,Module.finrank_prod]
  obtain ⟨C,hRead⟩ :=
    other_end_actual_normal_and_spatial_map_form_linear_equiv B J.toLinearMap n hN.1 hN.2.2
      hPos hDim
  have hSplit (u : TVec p) : ∃ a : ℝ, ∃ t : SpaceModel, u = a • n+J.toLinearMap t :=
    ⟨(C.symm u).1,(C.symm u).2,(C.apply_symm_apply u).symm.trans (hRead _)⟩
  have hk (u : SpaceModel) (hu : B (J u) (J u) = 1) : B (n+J u) (n+J u) = 0 := by
    have hn : B n n = -1 := hN.1
    have hnu : B n (J u) = 0 := hN.2.2 u
    have hAdd (t : TVec p) : B (n+J u) t = B n t + B (J u) t := by
      simp only [map_add, LinearMap.add_apply]
    calc
      _ = B (n+J u) n + B (n+J u) (J u) := (B (n+J u)).map_add _ _
      _ = 0 := by rw [hAdd n,hAdd (J u),hn,hnu,hR' u,hu]; norm_num
  exact ⟨hk v hv,hk w hw,
    (other_end_actual_normalized_native_null_pair_has_positive_common_screen
      B h (fun u t => hBs _ _) hPos n J.toLinearMap hN.1 hN.2.2 hR' hJ hSplit v w hv hw hne).1⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_two_distinct_true_native_velocities_give_nonzero_null_pair