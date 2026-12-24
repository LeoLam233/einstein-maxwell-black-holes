import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_GERM_SUPPORT
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_ORIGINAL_PHYSICAL_HOMEOMORPH_R6
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

/-- The near native lip is read by the same physical open chart,
not a new parametrization of the common zero set. -/
theorem other_end_actual_native_near_lip_chart_exact
    (D : H.OriginalOneSideCornerJetBox p) :
    let V := OriginalCornerTransversePlane D.axis
    let e := extChartAt STModel p
    let J := fun y : V => e p+D.frame (D.timeActualLip y,D.spatialActualLip y)
    let P := D.sameBoxOriginalWrittenToPhysical
    let Z := fun y : V => ((y,D.lip (y:SpaceModel)),D.timeActualLip y)
    Tendsto (P ∘ Z) (𝓝 (0:V)) (𝓝 p) ∧
    (∀ᶠ y in 𝓝 (0:V), J y ∈ e.target ∧ e.symm (J y) = P (Z y) ∧ e (P (Z y)) = J y) := by
  intro V e J P Z
  have hNear := D.same_box_lip_actual_spatial_time_and_side_near_center
  have hAt := hNear.self_of_nhds
  have ht0 : D.timeActualLip 0 = 0 := by
    change D.bPlus (D.spatialActualLip 0) = 0
    rw [D.spatialActualLip_zero,D.hp0]
  have Hc : ContinuousAt (fun y : V => (D.timeActualLip y,D.spatialActualLip y)) 0 :=
    hAt.2.1.continuousAt.prodMk hAt.1.continuousAt
  have hT : Tendsto (fun y : V => (D.timeActualLip y,D.spatialActualLip y))
      (𝓝 (0:V)) (𝓝 (0:ℝ × SpaceModel)) := by
    simpa only [ht0,D.spatialActualLip_zero,Prod.zero_eq_mk] using Hc.tendsto
  have hWin : Ioo (-D.d) D.d ×ˢ ball (0:SpaceModel) D.R ∈ 𝓝 (0:ℝ × SpaceModel) :=
    (isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨⟨neg_lt_zero.mpr D.d_pos,D.d_pos⟩,mem_ball_self D.R_pos⟩
  have hJc : Tendsto J (𝓝 (0:V)) (𝓝 (e p)) := by
    have h : ContinuousAt (fun a : ℝ × SpaceModel => e p+D.frame a) 0 :=
      continuousAt_const.add D.frame.continuous.continuousAt
    change Tendsto ((fun a : ℝ × SpaceModel => e p+D.frame a) ∘ fun y : V => (D.timeActualLip y,D.spatialActualLip y)) (𝓝 (0:V)) (𝓝 (e p))
    simpa only [map_zero,add_zero] using h.tendsto.comp hT
  have hE : ∀ᶠ y in 𝓝 (0:V), J y ∈ e.target ∧ e.symm (J y) = P (Z y) ∧ e (P (Z y)) = J y := by
    filter_upwards [hT.eventually hWin] with y hy
    have hz : J y ∈ e.target := D.chart hy
    have hP : e.symm (J y) = P (Z y) := by
      rw [D.same_box_original_written_to_physical_exact,D.same_box_original_spatial_time_frame_reads_coordinates]
      change e.symm (e p+D.frame (D.timeActualLip y,D.spatialActualLip y)) =
        e.symm (e p+D.frame (D.timeActualLip y,(y:SpaceModel)+D.lip (y:SpaceModel) • D.axis))
      rw [spatialActualLip,add_comm (D.lip (y:SpaceModel) • D.axis)]
    exact ⟨hz,hP,by rw [←hP]; exact e.right_inv hz⟩
  refine ⟨?_,hE⟩
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hEc : ContinuousAt e.symm (e p) :=
    (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source hp))
  have hc : Tendsto (e.symm ∘ J) (𝓝 (0:V)) (𝓝 p) := by
    simpa only [e.left_inv hp] using hEc.tendsto.comp hJc
  exact hc.congr' (hE.mono (fun _ h => h.2.1))

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.other_end_actual_native_near_lip_chart_exact