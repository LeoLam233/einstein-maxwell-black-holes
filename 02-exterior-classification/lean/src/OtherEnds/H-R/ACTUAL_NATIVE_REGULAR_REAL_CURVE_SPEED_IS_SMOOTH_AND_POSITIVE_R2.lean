import TOD6_OTHER_END_ACTUAL_CUT_BILINEAR_SAME_POINT_READ
import TOD6_OTHER_END_ACTUAL_NATIVE_BLOCK_INV_SYMM_AND_METRIC_READ
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2
import TOD2_ANY_END_KID_03_R3
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
open Set Filter Function Metric
open scoped Topology Manifold ContDiff Matrix BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The length density of an immersed native real curve is smooth and
strictly positive at the restart point for the same moving original metric.
All matrix components and the positive floor are read from the original end. -/
theorem OriginalKIDEndContext.other_end_actual_moving_cut_length_density_smooth_and_positive
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ (c : ℝ → SpaceModel) (t : ℝ), R < ‖c t‖ →
      ContDiffAt ℝ ∞ c t → deriv c t ≠ 0 →
      let B := fun z => otherEndCutBilinearWritten (Q.endMetric z)
      let m := fun u => Real.sqrt (B (c u) (deriv c u) (deriv c u))
      ContDiffAt ℝ ∞ m t ∧ 0 < m t := by
  obtain ⟨r,hr,hFloor⟩ := Q.raw.other_end_arbitrary_metricFloor Q.selectedEnd
  obtain ⟨b,_,hB⟩ := Q.other_end_actual_native_block_symm_inv_and_metric_read
  let R := max (max Q.R r) b
  refine ⟨R,hr.trans ((le_max_right _ _).trans (le_max_left _ _)),?_⟩
  intro c t hR hC hV B m
  let x := c t
  let p := Q.selectedEnd.ι x
  have hx : Q.R < ‖x‖ := ((le_max_left Q.R r).trans (le_max_left _ _)).trans_lt hR
  have hS (i j : Ix3) : ContDiffAt ℝ ∞ (fun y => Q.endMetric y i j) x :=
    Q.norm_actual_original_endMetric_contDiffAt_top p hx (by simp [p]) i j
  have hVel : ContDiffAt ℝ ∞ (deriv c) t := hC.derivWithin (by simp)
  have hCoord (i : Ix3) : ContDiffAt ℝ ∞ (fun y => deriv c y i) t :=
    (show SpaceModel →L[ℝ] ℝ from EuclideanSpace.proj i).contDiff.contDiffAt.comp t hVel
  have hSq : ContDiffAt ℝ ∞
      (fun u => ∑ i : Ix3, ∑ j : Ix3, Q.endMetric (c u) i j * deriv c u i * deriv c u j) t :=
    ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ =>
      (((hS i j).comp t hC).mul (hCoord i)).mul (hCoord j)))
  have hSquare : ContDiffAt ℝ ∞ (fun u => B (c u) (deriv c u) (deriv c u)) t := by
    exact hSq.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun u =>
      other_end_actual_cut_bilinear_written_reads_matrix _ _ _))
  let v := deriv c t
  obtain ⟨_,_,_,hPair⟩ := hB x ((le_max_right _ _).trans_lt hR)
  have hRead : B x v v = Q.raw.g (Q.selectedEnd.ι x)
      (mfderiv CutModel STModel Q.selectedEnd.ι x v) (mfderiv CutModel STModel Q.selectedEnd.ι x v) :=
    (other_end_actual_cut_bilinear_written_reads_matrix _ _ _).trans
      ((hPair v v).trans (Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric Q.selectedEnd x v v))
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hV
  have hpos : 0 < B x v v :=
    hRead.symm ▸ (mul_pos (by norm_num : (0:ℝ)<1/2) (sq_pos_of_pos hn)).trans_le
      (hFloor x (((le_max_right Q.R r).trans (le_max_left _ _)).trans_lt hR) v)
  exact ⟨hSquare.sqrt hpos.ne',Real.sqrt_pos.mpr hpos⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_moving_cut_length_density_smooth_and_positive
