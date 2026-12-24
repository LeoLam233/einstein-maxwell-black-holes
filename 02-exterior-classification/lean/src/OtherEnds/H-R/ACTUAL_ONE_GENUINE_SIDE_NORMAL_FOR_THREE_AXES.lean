import TOD6_OTHER_END_ACTUAL_EVERY_FAR_BOUNDARY_SIGNED_CUT_ROOM_R4
import TOD6_OTHER_END_ACTUAL_SIDE_UNIT_NORMALS_ALL_INTRINSIC_PAIRING_R4
import TOD6_OTHER_END_ACTUAL_ORDINARY_PHYSICAL_THREE_PAIRINGS_NOT_SMALL_R3
open Set Filter Function
open scoped Topology Manifold ContDiff Matrix
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

/-- Pick one and the same genuine cut-side normal for all three tests.
Its original h-unit normalization forces one native Cartesian metric
pairing away from zero, uniformly on the marked far end. No Euclidean
renormalization and no choice of a different normal for each axis. -/
theorem OriginalKIDEndContext.other_end_actual_one_genuine_side_normal_detected_by_three_native_axes
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x : SpaceModel, R < ‖x‖ →
      ∀ l : OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
      l.point = Q.selectedEnd.ι x → l.point ∉ Q.raw.outside →
      ∃ v : SpaceModel, OtherEndExactWrittenSideUnitNormalAt Q.selectedEnd.ι x l.germ (Q.endMetric x) v ∧
        ∃ i : Ix3, (1/6:ℝ) < |endMatrixPair (Q.endMetric x) (endUnitAxis i) v| := by
  classical
  obtain ⟨a,ha,hD⟩ := Q.other_end_actual_every_far_boundary_produces_same_signed_cut_room
  obtain ⟨b,_,hP⟩ := Q.raw.other_end_actual_far_unit_normal_not_three_small_physical_pairings Q.selectedEnd
  obtain ⟨c,_,hC⟩ := Q.other_end_actual_native_block_symm_inv_and_metric_read
  let R := max a (max b c)
  refine ⟨R,ha.trans (le_max_left _ _),?_⟩
  intro x hx l he ho
  obtain ⟨D⟩ := hD x ((le_max_left a _).trans_lt hx) l he ho
  obtain ⟨_,_,_,hMetric⟩ := hC x (((le_max_right b c).trans (le_max_right a _)).trans_lt hx)
  have hPhys := (hMetric D.v D.v).trans
    (Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric Q.selectedEnd x D.v D.v)
  obtain ⟨i,hi⟩ := hP x (((le_max_left b c).trans (le_max_right a _)).trans_lt hx) D.v
    (hPhys.symm.trans D.v_unit)
  have hDiff : fderiv ℝ D.g x ≠ 0 := by
    intro h
    have hw := D.g_row D.w
    rw [D.w_unit,mul_one,h,_root_.zero_apply] at hw
    exact D.d_pos.ne' hw.symm
  refine ⟨D.v,⟨D.A,D.f,D.g,D.c,D.germ.symm,D.signs,D.f0,D.g0,
    D.f_smooth.differentiableAt (by simp),D.g_smooth.differentiableAt (by simp),
    hDiff,D.c_pos,D.v_unit,D.f_row⟩,i,?_⟩
  have hRow : endMatrixPair (Q.endMetric x) (endUnitAxis i) D.v =
      ∑ j : Ix3, endH Q.raw.g Q.selectedEnd.ι x i j * D.v j := by
    change (∑ k : Ix3, ∑ j : Ix3, endH Q.raw.g Q.selectedEnd.ι x k j *
      (if i=k then 1 else 0) * D.v j) = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hn
      exact (hn (Finset.mem_univ i)).elim
  rwa [hRow]

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_one_genuine_side_normal_detected_by_three_native_axes
