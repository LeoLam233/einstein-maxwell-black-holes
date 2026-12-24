import TOD6_HORIZON_ACTUAL_CORNER_SIGNED_CONTINUATIONS_EXACT_SELECTED_SIDE
import TOD6_HORIZON_ACTUAL_CORNER_SAME_BOX_WRITTEN_INVERSE_AFFINE_EXACT_R2
import TOD6_HORIZON_ACTUAL_CORNER_WRITTEN_SIGNED_HEIGHT_CONORMALS_EXACT_R4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

/-- Produce the two physical smooth constraints, including the exact
orientation of the continued ambient conormals, for the selected
original local corner side. The chart remains the original extChart. -/
theorem actualS1_same_original_ambient_signed_defining_germ_keeps_an_entire_shared_smooth_room
    (D : H.OriginalOneSideCornerJetBox p) :
    let z := extChartAt STModel p p
    ∃ side : Set M, ∃ f g : SpaceTimeModel → ℝ,
      IsOpen side ∧ p ∈ closure side ∧ side ⊆ H.outside ∧
      (∀ᶠ q in 𝓝 p, q ∈ side ↔
        D.lip ((D.sameBoxOriginalWrittenToPhysical.symm q).1.1:SpaceModel) <
          (D.sameBoxOriginalWrittenToPhysical.symm q).1.2 ∧ q ∈ H.outside) ∧
      f z = 0 ∧ g z = 0 ∧ ContDiffAt ℝ ∞ f z ∧ ContDiffAt ℝ ∞ g z ∧
      (∀ᶠ w in 𝓝 z,ContDiffAt ℝ ∞ f w ∧ ContDiffAt ℝ ∞ g w) ∧
      fderiv ℝ f z = originalCornerAmbientConormal D.frame (fderiv ℝ D.lowerSpatialContinuation 0) ∧
      fderiv ℝ g z = -originalCornerAmbientConormal D.frame (fderiv ℝ D.upperSpatialContinuation 0) ∧
      (∀ᶠ q in 𝓝 p, q ∈ side ↔
        0 < f (extChartAt STModel p q) ∧ 0 < g (extChartAt STModel p q)) := by
  intro z
  let V := OriginalCornerTransversePlane D.axis
  let W := D.sameBoxOriginalWrittenToPhysical
  let T := originalCornerTransverseContinuousFrame D.axis D.unit_axis
  let τ := fun v : SpaceTimeModel => (D.frame.symm (v-z)).1
  let X := fun v : SpaceTimeModel => (D.frame.symm (v-z)).2
  let f := fun v => τ v - D.lowerSpatialContinuation (X v)
  let g := fun v => D.upperSpatialContinuation (X v) - τ v
  obtain ⟨e,side,hpe,he0,hS,hOut,_,hLabel,_,hClose⟩ := D.same_box_selected_actual_side_original_ambient_quadrant_chart
  have hJ : W.symm p = 0 := D.actual_corner_same_box_written_inverse_affine_exact p |>.trans (by simp)
  have hT : Tendsto W.symm (𝓝 p) (𝓝 (0:(V × ℝ) × ℝ)) := by
    have hpt : p ∈ W.target :=
      (congrArg (fun q : M => q ∈ W.target) D.same_box_original_written_to_physical_zero.2).mp
        (W.map_source D.same_box_original_written_to_physical_zero.1)
    simpa only [hJ] using (W.symm.continuousOn.continuousAt (W.open_target.mem_nhds hpt)).tendsto
  have hX : X z = 0 := by simp [X]
  have hτ : τ z = 0 := by simp [τ]
  have hB := D.same_box_both_graph_continuations_smooth_on_actual_lip_germ.self_of_nhds
  rw [D.spatialActualLip_zero] at hB
  have h0 := D.same_box_continued_height_values_on_lip 0 (mem_ball_self D.v_pos)
    (by simpa only [D.lip0,Prod.zero_eq_mk] using D.room0)
  have hP0 : D.upperSpatialContinuation 0 = 0 := by
    change (D.jp ((originalCornerVerticalTrueRightInverse D.axis D.unit_axis) 0)).1 = 0
    rw [map_zero]
    simpa only [D.lip0,zero_smul,zero_add,D.hp0,Prod.zero_eq_mk] using h0.1
  have hQ0 : D.lowerSpatialContinuation 0 = 0 := by
    change (D.jq ((originalCornerVerticalTrueRightInverse D.axis D.unit_axis) 0)).1 = 0
    rw [map_zero]
    simpa only [D.lip0,zero_smul,zero_add,D.hp0,Prod.zero_eq_mk] using h0.2
  have hc : ContDiff ℝ ∞ (fun v : SpaceTimeModel => D.frame.symm (v-z)) :=
    D.frame.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  let R := originalCornerVerticalTrueRightInverse D.axis D.unit_axis
  have Rz : (R∘X) z∈D.room := by
    change R (X z)∈D.room
    rw [hX,map_zero]
    exact D.room0
  have RC : Continuous (R∘X) := R.continuous.comp hc.snd.continuous
  have smoothRoom : ∀ᶠ w in 𝓝 z,ContDiffAt ℝ ∞ f w ∧ ContDiffAt ℝ ∞ g w := by
    filter_upwards [RC.continuousAt.tendsto.eventually (D.room_open.eventually_mem Rz)] with w W
    have L : ContDiffAt ℝ ∞ D.lowerSpatialContinuation (X w) :=
      ((D.jq_smooth _ W).contDiffAt (D.room_open.mem_nhds W)).fst.comp (X w) R.contDiff.contDiffAt
    have U : ContDiffAt ℝ ∞ D.upperSpatialContinuation (X w) :=
      ((D.jp_smooth _ W).contDiffAt (D.room_open.mem_nhds W)).fst.comp (X w) R.contDiff.contDiffAt
    exact ⟨hc.fst.contDiffAt.sub (L.comp w hc.snd.contDiffAt),
      (U.comp w hc.snd.contDiffAt).sub hc.fst.contDiffAt⟩
  have hfD := (original_corner_written_height_inequalities_exact_ambient_conormals D.frame z z
    D.lowerSpatialContinuation (by simpa only [X,hX] using hB.2.differentiableAt (by simp))).1.fderiv
  have hgD := (original_corner_written_height_inequalities_exact_ambient_conormals D.frame z z
    D.upperSpatialContinuation (by simpa only [X,hX] using hB.1.differentiableAt (by simp))).2.fderiv
  have hCl : p ∈ closure side := (hClose p hpe).mpr (by rw [he0]; exact ⟨le_rfl,le_rfl⟩)
  refine ⟨side,f,g,hS,hCl,hOut,(show ∀ᶠ q in 𝓝 p, q ∈ e.source from e.open_source.mem_nhds hpe).mono hLabel,by simp [f,hX,hτ,hQ0],by simp [g,hX,hτ,hP0],?_ ,?_ ,smoothRoom,?_ ,?_ ,?_⟩
  · exact hc.fst.contDiffAt.sub ((hX.symm ▸ hB.2).comp z hc.snd.contDiffAt)
  · exact ((hX.symm ▸ hB.1).comp z hc.snd.contDiffAt).sub hc.fst.contDiffAt
  · simpa only [f,τ,X,hX] using hfD
  · simpa only [g,τ,X,hX] using hgD
  obtain ⟨v,hv,c,hc,hSigns⟩ := D.actual_corner_same_signed_constraints_read_selected_side_on_cylinder
  let A : Set ((V × ℝ) × ℝ) :=
    ((ball (0:V) v ×ˢ Ioo (-c) c) ∩ T ⁻¹' ball (0:SpaceModel) D.R) ×ˢ Ioo (-D.d) D.d
  have hAo : IsOpen A :=
    (((isOpen_ball.prod isOpen_Ioo).inter (isOpen_ball.preimage T.continuous)).prod isOpen_Ioo)
  have hA0 : (0:(V × ℝ) × ℝ) ∈ A := by
    exact ⟨⟨⟨mem_ball_self hv,⟨neg_lt_zero.mpr hc,hc⟩⟩,by simp only [Set.mem_preimage,Prod.fst_zero,map_zero]; exact mem_ball_self D.R_pos⟩,
      ⟨neg_lt_zero.mpr D.d_pos,D.d_pos⟩⟩
  have hpt : p ∈ W.target :=
    (congrArg (fun q : M => q ∈ W.target) D.same_box_original_written_to_physical_zero.2).mp
      (W.map_source D.same_box_original_written_to_physical_zero.1)
  filter_upwards [e.open_source.mem_nhds hpe,W.open_target.mem_nhds hpt,hT.eventually (hAo.mem_nhds hA0)]
    with q hq hqT hqA
  let w := W.symm q
  have hRw : D.sameBoxOriginalSpatialTimeFrame w = extChartAt STModel p q-z := by
    change D.sameBoxOriginalSpatialTimeFrame (D.sameBoxOriginalWrittenToPhysical.symm q) = _
    rw [D.actual_corner_same_box_written_inverse_affine_exact q,ContinuousLinearEquiv.apply_symm_apply]
  have hXY : (τ (extChartAt STModel p q), X (extChartAt STModel p q)) = (w.2,T w.1) := by
    change D.frame.symm (extChartAt STModel p q-z) = _
    rw [←hRw,D.same_box_original_spatial_time_frame_reads_coordinates,D.frame.symm_apply_apply]
    rfl
  obtain ⟨⟨⟨hy,ht⟩,hs⟩,hτq⟩ := hqA
  have hQ : (extChartAt STModel p).symm (z+D.frame (w.2,T w.1)) = q := by
    exact (D.same_box_original_written_to_physical_exact w).symm.trans (W.right_inv hqT)
  have hh := hSigns w.1.1 hy w.1.2 ht w.2 ⟨hτq,hs⟩
  change (_ ↔ D.lip (w.1.1:SpaceModel) < w.1.2 ∧ (extChartAt STModel p).symm (z+D.frame (w.2,T w.1)) ∈ H.outside) at hh
  rw [hQ] at hh
  rw [hLabel q hq]
  have hTa : τ (extChartAt STModel p q) = w.2 := by
    have h := congrArg (fun v : ℝ × SpaceModel => v.1) hXY
    exact h
  have hXT : X (extChartAt STModel p q) = T w.1 := by
    have h := congrArg (fun v : ℝ × SpaceModel => v.2) hXY
    exact h
  have hXa : X (extChartAt STModel p q) = (w.1.1:SpaceModel)+w.1.2 • D.axis :=
    hXT.trans (show T w.1 = (w.1.1:SpaceModel)+w.1.2 • D.axis from rfl)
  exact hh.symm.trans (by rw [show f (extChartAt STModel p q) = τ (extChartAt STModel p q) - D.lowerSpatialContinuation (X (extChartAt STModel p q)) from rfl,
    show g (extChartAt STModel p q) = D.upperSpatialContinuation (X (extChartAt STModel p q)) - τ (extChartAt STModel p q) from rfl,hTa,hXa])

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actualS1_same_original_ambient_signed_defining_germ_keeps_an_entire_shared_smooth_room
