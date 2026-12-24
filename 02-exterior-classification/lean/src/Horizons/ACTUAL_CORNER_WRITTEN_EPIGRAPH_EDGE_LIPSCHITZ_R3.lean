import TOD6_HORIZON_ACTUAL_CORNER_WRITTEN_FAMILY_EXACT_EPIGRAPH_R3
import TOD2_WEDGE_ACTUAL_EDGE_GRAPH_R3

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The exact original edge selected by the sign label is Lipschitz
on the true transverse disk, with modulus from the original gap
and the same strictly positive vertical derivative. -/
theorem horizon_corner_true_written_epigraph_edge_is_Lipschitz
    (d : SpaceModel → ℝ) (dC : Continuous d) (axis : SpaceModel)
    (S : Set SpaceModel) (a : SpaceModel → ℝ) (l h κ : ℝ) (K : NNReal)
    (hκ : 0 < κ) (hLip : LipschitzWith K d)
    (hRead : ∀ y ∈ S, a y ∈ Ioo l h ∧ d (a y • axis+y) = 0 ∧
      ∀ t ∈ Ioo l h, (0 < d (t • axis+y) ∧ 0 < fderiv ℝ d (t • axis+y) axis) ↔ a y < t)
    (hSlope : ∀ y ∈ S, ∀ t ∈ Ioo l h, 0 < d (t • axis+y) →
      ContDiffAt ℝ (1+1) d (t • axis+y) ∧
        (fderiv ℝ d (t • axis+y) axis ≤ -κ ∨ κ ≤ fderiv ℝ d (t • axis+y) axis)) :
    ∀ u ∈ S, ∀ v ∈ S, |a u-a v| ≤ ((K:ℝ)/κ)*‖u-v‖ := by
  let f := fun (y : SpaceModel) (t : ℝ) => d (t • axis+y)
  refine original_wedge_actual_edge_Lipschitz S a f (K:ℝ) κ hκ (fun u hu => (hRead u hu).2.1) ?_ ?_
  · intro u hu v hv huv
    rcases lt_or_eq_of_le huv with hLt|hEq
    · have hC : Continuous (f u) := dC.comp ((continuous_id.smul continuous_const).add continuous_const)
      apply original_wedge_true_vertical_gap_meets_edge (f u) l h κ (a u) (a v) hκ.le hLt
        (hRead u hu).1 (hRead v hv).1 hC.continuousOn (hRead u hu).2.1
      intro t ht
      have hI : t ∈ Ioo l h := ⟨(hRead u hu).1.1.trans ht.1,ht.2.trans (hRead v hv).1.2⟩
      obtain ⟨hPos,hSign⟩ := ((hRead u hu).2.2 t hI).mpr ht.1
      obtain ⟨hS,hG⟩ := hSlope u hu t hI hPos
      have hM : HasDerivAt (fun t : ℝ => t • axis+u) axis t := by
        simpa only [id_eq,one_smul] using (((hasDerivAt_id t).smul_const axis).add_const u)
      exact ⟨fderiv ℝ d (t • axis+u) axis,
        (hS.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t hM,
        hG.resolve_left (not_le_of_gt ((neg_lt_zero.mpr hκ).trans hSign))⟩
    · rw [←hEq,sub_self,mul_zero]
      exact le_of_eq (hRead u hu).2.1.symm
  · intro u _ v _ t
    have h := hLip.dist_le_mul (t • axis+u) (t • axis+v)
    rw [Real.dist_eq,dist_eq_norm,add_sub_add_left_eq_sub] at h
    exact h

end
end EMClassification
#print axioms EMClassification.horizon_corner_true_written_epigraph_edge_is_Lipschitz
