import TOD2_REALIZATION_KN_ACTUAL_PUBLISHED_ATLAS_AND_MANIFOLD_R2

/-! The identity of physical points is a diffeomorphism between the
original product atlas and the published four-axis atlas. This
transports the genuine time/radial/sphere observables to exactly
the chart structure of the classification definition. -/
namespace EMClassification
open Set Filter Function Topology
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

variable {E F X:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [ChartedSpace E X]

theorem actualLinearReceiving_same_point_smooth_both_ways
    [IsManifold (modelWithCornersSelf ℝ E) ∞ X] (L:E≃L[ℝ]F) :
    let _ : ChartedSpace F X:=actualLinearReceivingChartedSpace L
    ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ F) ∞ (id:X→X)∧
      ContMDiff (modelWithCornersSelf ℝ F) (modelWithCornersSelf ℝ E) ∞ (id:X→X) := by
  let _ : ChartedSpace F X:=actualLinearReceivingChartedSpace L
  let _ : IsManifold (modelWithCornersSelf ℝ F) ∞ X :=
    actual_linear_receiving_atlas_has_same_smooth_transition L
  let I:=modelWithCornersSelf ℝ E
  let J:=modelWithCornersSelf ℝ F
  have fwd (p:X) : ContMDiffAt I J ∞ (id:X→X) p := by
    let a:=chartAt E p
    let b:=chartAt F p
    have aP:p∈a.source := mem_chart_source E p
    have bP:p∈b.source := mem_chart_source F p
    have D : b p=L (a p) := rfl
    have A : ContMDiffAt I I ∞ a p :=
      (contMDiffOn_chart (I:=I) (x:=p)).contMDiffAt (a.open_source.mem_nhds aP)
    have H : ContMDiffAt I J ∞ L (a p) := L.contDiff.contDiffAt.contMDiffAt
    have B : ContMDiffAt J J ∞ b.symm (L (a p)) := by
      rw [←D]
      exact (contMDiffOn_chart_symm (I:=J) (x:=p)).contMDiffAt
        (b.open_target.mem_nhds (b.map_source bP))
    apply (B.comp p (H.comp p A)).congr_of_eventuallyEq
    filter_upwards [b.open_source.mem_nhds bP] with x hx
    change x=b.symm (L (a x))
    change x=b.symm (b x)
    exact (b.left_inv hx).symm
  have back (p:X) : ContMDiffAt J I ∞ (id:X→X) p := by
    let a:=chartAt E p
    let b:=chartAt F p
    have aP:p∈a.source := mem_chart_source E p
    have bP:p∈b.source := mem_chart_source F p
    have D : b p=L (a p) := rfl
    have B : ContMDiffAt J J ∞ b p :=
      (contMDiffOn_chart (I:=J) (x:=p)).contMDiffAt (b.open_source.mem_nhds bP)
    have H : ContMDiffAt J I ∞ L.symm (b p) := L.symm.contDiff.contDiffAt.contMDiffAt
    have A : ContMDiffAt I I ∞ a.symm (L.symm (b p)) := by
      rw [D,L.symm_apply_apply]
      exact (contMDiffOn_chart_symm (I:=I) (x:=p)).contMDiffAt
        (a.open_target.mem_nhds (a.map_source aP))
    apply (A.comp p (H.comp p B)).congr_of_eventuallyEq
    filter_upwards [a.open_source.mem_nhds aP] with x hx
    change x=a.symm (L.symm (b x))
    change x=a.symm (L.symm (L (a x)))
    rw [L.symm_apply_apply,a.left_inv hx]
  exact ⟨fwd,back⟩

end
end EMClassification
#print axioms EMClassification.actualLinearReceiving_same_point_smooth_both_ways
