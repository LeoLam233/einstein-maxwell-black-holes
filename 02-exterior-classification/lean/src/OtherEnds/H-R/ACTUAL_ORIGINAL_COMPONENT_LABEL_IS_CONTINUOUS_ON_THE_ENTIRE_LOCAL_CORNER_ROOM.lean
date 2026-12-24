import TOD6_OTHER_END_ACTUAL_TRUE_CORNER_ROOM_AND_ROOT_ROOM_SHARE_BOTH_FIELDS_R2
import TOD6_OTHER_END_ACTUAL_TRUE_CORNER_DIFFERENCE_IS_THE_COMMON_INTERIOR_AXIS
import TOD6_OTHER_END_ACTUAL_CENTERED_PROJECTED_LABELS_RETAIN_ALL_NEAR_DOUBLE_ZEROS_R3
import TOD6_OTHER_END_ACTUAL_FIXED_PROJECTION_NATIVE_CARTESIAN_PRODUCT
import TOD6_OTHER_END_ACTUAL_NATIVE_CUT_PAIR_UNIT_OP_BOUND
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
open Tod4
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Through each genuine corner there is a continuous local choice of
original boundary label on all nearby zeros of the two true sheets. The
whole choice retains the initial side and the closure of the very same
component; the local axis w-v can shrink with the angle. -/
theorem OriginalKIDEndContext.other_end_actual_marked_component_has_a_continuous_label_section_near_each_original_corner_double_zero
    (Q : OriginalKIDEndContext (M:=M) (S:=S)) :
    ∃ R ≥ Q.selectedEnd.R₀, ∀ x₀ : Q.raw.outside, ∀ s : ℝ,
      ∀ B : OtherEndOriginalCornerSheetRoom Q x₀ s, R < ‖B.c.x‖ →
      ∃ L : SpaceModel → OriginalExteriorSideGerm (originalExteriorSideLabels Q.raw.outside),
        L B.c.x=B.c.l ∧ (∀ᶠ y in 𝓝 B.c.x, ContinuousAt L y) ∧
        ∀ᶠ y in 𝓝 B.c.x, B.f y=0 → B.g y=0 →
          (L y).point=Q.selectedEnd.ι y ∧ (L y).germ=𝓝[B.A] (Q.selectedEnd.ι y) ∧
          (L y).point ∉ Q.raw.outside ∧ L y ∈ closure {k | ∃ t ∈ Q.raw.cutComponent x₀, t.val=k.point} := by
  obtain ⟨r₁,hr,hD⟩ := Q.other_end_actual_same_corner_sheet_geometry_is_the_pressure_root_geometry
  obtain ⟨r₂,_,C,hC,hOp⟩ := Q.other_end_actual_native_cut_pair_all_far_unit_op_bound
  obtain ⟨r₃,_,hFloor⟩ := Q.raw.other_end_arbitrary_metricFloor Q.selectedEnd
  obtain ⟨r₄,_,hRead⟩ := Q.other_end_actual_native_block_symm_inv_and_metric_read
  let R := max (max r₁ r₂) (max r₃ r₄)
  refine ⟨R,hr.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro x₀ s B hX
  let x := B.c.x
  let v := B.c.v
  let w := B.c.w
  let e := w-v
  let F := otherEndNativeCutPair (Q.endMetric x)
  have h₁ : r₁ < ‖x‖ := ((le_max_left r₁ r₂).trans (le_max_left _ _)).trans_lt hX
  have h₂ : r₂ < ‖x‖ := ((le_max_right r₁ r₂).trans (le_max_left _ _)).trans_lt hX
  have h₃ : r₃ < ‖x‖ := ((le_max_left r₃ r₄).trans (le_max_right _ _)).trans_lt hX
  have h₄ : r₄ < ‖x‖ := ((le_max_right r₃ r₄).trans (le_max_right _ _)).trans_lt hX
  obtain ⟨D,_,hA,hDf,hDg,hN,hN'⟩ := hD x₀ s B h₁
  obtain ⟨hSym,hOp'⟩ := hOp x h₂
  obtain ⟨_,_,_,hMat⟩ := hRead x h₄
  have hRep (a b : SpaceModel) : F a b = endMatrixPair (Q.endMetric x) a b :=
    other_end_actual_native_cut_pair_reads_same_matrix _ _ _
  have hPhysical (a b : SpaceModel) := (hRep a b).trans ((hMat a b).trans
    (Q.raw.other_end_actual_cut_bilinear_reads_same_physical_metric Q.selectedEnd x a b))
  have hv : F v v=1 := (hPhysical v v).trans B.c.data.1
  have hw : F w w=1 := (hPhysical w w).trans B.c.data.2.1
  let a := F (v-w) (v-w)/2
  have hd : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr B.c.data.2.2.1)
  have hGap : 0 < F (v-w) (v-w) := (hPhysical (v-w) (v-w)).symm ▸
    (mul_pos (by norm_num : (0:ℝ)<1/2) (sq_pos_of_pos hd)).trans_le (hFloor x h₃ (v-w))
  have ha : 0 < a := half_pos hGap
  obtain ⟨hv',hw'⟩ := other_end_actual_corner_difference_has_the_same_half_gap_on_both_inward_normals
    F hSym v w hv hw
  have he : e ≠ 0 := sub_ne_zero.mpr (Ne.symm B.c.data.2.2.1)
  obtain ⟨_,E,_,_,_,_,hE⟩ := other_end_actual_fixed_projection_has_native_cartesian_product e he
  let K : NNReal := ⟨C*‖E.toContinuousLinearMap‖/a+1,by positivity⟩
  have hK : C*‖E.toContinuousLinearMap‖/a < (K:ℝ) := lt_add_of_pos_right _ zero_lt_one
  have hDf' (u : SpaceModel) : fderiv ℝ D.f x u=D.c*F D.v u := by
    rw [hSym D.v u,hRep]; exact D.f_row u
  have hDg' (u : SpaceModel) : fderiv ℝ D.g x u=D.d*F D.w u := by
    rw [hSym D.w u,hRep]; exact D.g_row u
  obtain ⟨f,g,_,_,_,_,_,_,δ,hδ,τ,hτ,T,hT,hT0,_,_,hRoot⟩ :=
    D.actual_projected_geometry_and_whole_room_from_one_fixed_axis x₀ B.c.marked B.c.in_component_closure
      Q.selectedEnd.R₀ (hr.trans_lt h₁) (hr.trans_lt h₁) e E hE F a C K ha hC.le hK
      (by rw [hN]; exact hv'.ge) (by rw [hN']; exact hw'.ge)
      (fun u => by rw [hSym D.v u]; exact hOp' D.v ((hRep _ _).trans D.v_unit) u)
      (fun u => by rw [hSym D.w u]; exact hOp' D.w ((hRep _ _).trans D.w_unit) u) hDf' hDg'
  have hZ := other_end_actual_projected_section_retains_all_native_double_zeros
    x E D.f D.g f g δ τ hδ hτ (fun y hy => by
      obtain ⟨hs,ht,hf,hg,hM,hN,_,_,_,_,_⟩ := hRoot y hy
      exact ⟨hs,ht,hf,hg,hM,hN⟩)
  let u (y : SpaceModel) := (E.symm (y-x)).1
  have hux : u x=0 := by simp [u]
  have hU : Continuous u := continuous_fst.comp (E.symm.continuous.comp (continuous_id.sub continuous_const))
  refine ⟨T ∘ u,by change T (u x)=_; rw [hux,hT0],?_,?_⟩
  · have hmem : u x ∈ ball 0 δ := hux.symm ▸ mem_ball_self hδ
    filter_upwards [hU.continuousAt (isOpen_ball.mem_nhds hmem)] with y hy
    exact (hT.continuousAt (isOpen_ball.mem_nhds hy)).comp hU.continuousAt
  · filter_upwards [hZ] with y hy
    intro hF hG
    obtain ⟨hU',_,hEq⟩ := hy (hDf.symm ▸ hF) (hDg.symm ▸ hG)
    obtain ⟨_,_,_,_,_,_,hPt,hGr,hO,hCl,_⟩ := hRoot (u y) hU'
    have hE' : (T (u y)).point = Q.selectedEnd.ι y :=
      hPt.trans (congrArg Q.selectedEnd.ι hEq.symm)
    exact ⟨hE',by rw [←hA,←hE']; exact hGr,hO,hCl⟩

end
end EMClassification
#print axioms EMClassification.OriginalKIDEndContext.other_end_actual_marked_component_has_a_continuous_label_section_near_each_original_corner_double_zero
