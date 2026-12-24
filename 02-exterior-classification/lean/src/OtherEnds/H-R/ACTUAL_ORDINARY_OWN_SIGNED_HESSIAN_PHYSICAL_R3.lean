import TOD6_HORIZON_ACTUAL_PHYSICAL_GRAPH_FRONTIER_GERM_R2
import TOD6_HORIZON_ACTUAL_SAME_REWRITTEN_HEIGHT_TOTALLY_GEODESIC_R6
import TOD6_OTHER_END_ACTUAL_WRITTEN_SHEET_HESSIAN_ENTIRE_KERNEL_R7
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The literal signed defining function of the actual ordinary smooth
box has an exact covariant Hessian on its physical tangent plane. -/
theorem ClassificationInput.ActualHorizonGraphBox.other_end_actual_own_signed_hessian_on_ordinary_sheet
    {H : ClassificationInput (M:=M) (S:=S)} {p : M} {V : Set M}
    (D : H.ActualHorizonGraphBox p V) (hD : D.OriginalSmoothPhysicalHorizon) :
    let z := extChartAt STModel p p
    let G := coordTensor H.g p
    let F := (fluxBoxFrame 1 (by norm_num)).trans D.L
    let f := fun q : SpaceTimeModel => D.b (F.symm (q-z)).2-(F.symm (q-z)).1
    ∀ u v : SpaceTimeModel,
      originalCornerAmbientConormal F (fderiv ℝ D.b 0) u = 0 →
      originalCornerAmbientConormal F (fderiv ℝ D.b 0) v = 0 →
      fderiv ℝ (fderiv ℝ f) z u v = fderiv ℝ f z (chartGamma G z u v) := by
  intro z G F f
  let L : (SpaceModel × ℝ) ≃L[ℝ] SpaceTimeModel := (ContinuousLinearEquiv.prodComm ℝ SpaceModel ℝ).trans F
  let w : SpaceModel × ℝ := (0,D.b 0)
  have h0 : w = 0 := by simp [w,D.center]
  have hGerm : ∀ᶠ y : SpaceModel × ℝ in 𝓝 w,
      (extChartAt STModel p).symm (z+L (y-w)) ∈ H.HplusClosed ↔ y.2 = D.b y.1 := by
    have h := ((ContinuousLinearEquiv.prodComm ℝ SpaceModel ℝ).continuous.tendsto w).eventually
      (show ∀ᶠ y : ℝ × SpaceModel in 𝓝 ((ContinuousLinearEquiv.prodComm ℝ SpaceModel ℝ) w),
        (extChartAt STModel p).symm (z+F y) ∈ H.HplusClosed ↔ y.1 = D.b y.2 from by
        rw [h0,map_zero]
        exact D.actual_closed_horizon_same_graph_frontier)
    filter_upwards [h] with y hy
    rw [h0,sub_zero]
    change (extChartAt STModel p).symm (z+F (y.2,y.1)) ∈ H.HplusClosed ↔ y.2 = D.b y.1
    exact hy
  have hDcopy := hD
  obtain ⟨r,hr,hb,_⟩ := hDcopy
  have hb' := hb.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hT := D.actual_same_rewritten_height_totally_geodesic hD p (mem_extChartAt_source p)
    L.toContinuousLinearMap L.injective D.b (ball 0 r) isOpen_ball 0 (mem_ball_self hr) hb hGerm
  have hX : (fun y : SpaceModel => z+L ((y,D.b y)-w)) =
      (fun y : SpaceModel => z+F (D.b y,y)) := by
    funext y
    rw [h0,sub_zero]
    rfl
  change (∀ a b : SpaceModel, ∃ c : SpaceModel,
    fderiv ℝ (fun y : SpaceModel => z+L ((y,D.b y)-w)) 0 c =
      immersionSecond G (fun y : SpaceModel => z+L ((y,D.b y)-w)) 0 a b) at hT
  rw [hX] at hT
  have hTG (a b : SpaceModel) : originalCornerAmbientConormal F (fderiv ℝ D.b 0)
      (immersionSecond G (fun y => z+F (D.b y,y)) 0 a b) = 0 := by
    obtain ⟨w',hw'⟩ := hT a b
    rw [←hw']
    have hg : (fun y : SpaceModel => z+F (D.b y,y)) = fun y => z+normWedgeGraph F D.b y := rfl
    rw [hg,show fderiv ℝ (fun y : SpaceModel => z+normWedgeGraph F D.b y) 0 =
      fderiv ℝ (normWedgeGraph F D.b) 0 from by
        have hd := (F.toContinuousLinearMap.hasFDerivAt.comp 0
          ((hb'.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_id 0)))
        exact hd.const_add z |>.fderiv.trans hd.fderiv.symm]
    rw [norm_wedge_real_graph_tangent F D.b 0 w' (hb'.differentiableAt (by simp))]
    unfold originalCornerAmbientConormal
    rw [ContinuousLinearMap.comp_apply]
    change originalCornerCommonBoxConormal (fderiv ℝ D.b 0)
      (F.symm (F (fderiv ℝ D.b 0 w',w'))) = 0
    rw [F.symm_apply_apply]
    exact sub_self _
  have hf : f = fun q : SpaceTimeModel => (-1:ℝ)*((F.symm (q-z)).1-D.b (F.symm (q-z)).2) := by
    funext q
    dsimp [f]
    ring
  rw [hf]
  exact other_end_actual_same_written_sheet_signed_hessian_on_entire_kernel
    G F z D.b D.center hb' (-1) hTG

end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualHorizonGraphBox.other_end_actual_own_signed_hessian_on_ordinary_sheet
