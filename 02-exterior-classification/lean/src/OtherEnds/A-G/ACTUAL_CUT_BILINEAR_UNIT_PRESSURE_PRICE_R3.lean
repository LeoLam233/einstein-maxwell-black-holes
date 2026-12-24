import TOD6_OTHER_END_ACTUAL_UNIT_INWARD_PAIR_OPERATOR_BOUND
import TOD6_OTHER_END_ACTUAL_WHOLE_MARKED_METRIC_UPPER
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2
import TOD6_OTHER_END_ACTUAL_NATIVE_CUT_NORMAL_SCALING_NULL
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The Cartesian chart carries the same actual cut bilinear form
on all pairs, preserving the original covectors used for pressure. -/
def ClassificationInput.otherEndActualCutBilinear
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x : SpaceModel) : SpaceModel →ₗ[ℝ] SpaceModel →ₗ[ℝ] ℝ := by
  let J : SpaceModel →L[ℝ] SpaceTimeModel := mfderiv CutModel STModel E.ι x
  exact
    { toFun := fun u => (H.g (E.ι x) (J u)).toLinearMap.comp J.toLinearMap
      map_add' := by
        intro u v
        ext w
        change H.g (E.ι x) (J (u+v)) (J w) =
          H.g (E.ι x) (J u) (J w) + H.g (E.ι x) (J v) (J w)
        rw [map_add J]
        exact congrArg (fun f : SpaceTimeModel →L[ℝ] ℝ => f (J w)) (map_add (H.g (E.ι x)) (J u) (J v))
      map_smul' := by
        intro s u
        ext w
        change H.g (E.ι x) (J (s • u)) (J w) = s * H.g (E.ι x) (J u) (J w)
        rw [map_smul J]
        exact congrArg (fun f : SpaceTimeModel →L[ℝ] ℝ => f (J w)) (map_smul (H.g (E.ι x)) s (J u)) }

theorem ClassificationInput.other_end_actual_cut_bilinear_reads_same_physical_metric
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x u v : SpaceModel) :
    H.otherEndActualCutBilinear E x u v = H.g (E.ι x)
      (mfderiv CutModel STModel E.ι x u) (mfderiv CutModel STModel E.ι x v) := rfl

theorem ClassificationInput.other_end_actual_remote_cut_unit_pair_op_bound
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) :
    ∃ R ≥ E.R₀, ∃ C > 0, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ n w, H.otherEndActualCutBilinear E x n n = 1 →
        |H.otherEndActualCutBilinear E x w n| ≤ C*‖w‖ := by
  obtain ⟨R,hR,hLo⟩ := H.other_end_arbitrary_metricFloor E
  obtain ⟨C,hC,hHi⟩ := H.other_end_actual_whole_marked_metric_uniform_upper E
  refine ⟨R,hR,Real.sqrt C,Real.sqrt_pos.mpr hC,?_⟩
  intro x hx n w hN
  refine other_end_actual_unit_inward_pair_operator_bound (H.otherEndActualCutBilinear E x) C hC.le
    (fun u v => actualMetric_symmetry H.g H.lorentz (E.ι x) _ _) ?_ (hHi x (hR.trans_lt hx)) n w hN
  intro y
  exact (by positivity : 0 ≤ (1/2:ℝ)*‖y‖^2).trans (hLo x hx y)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_cut_bilinear_reads_same_physical_metric
#print axioms EMClassification.ClassificationInput.other_end_actual_remote_cut_unit_pair_op_bound