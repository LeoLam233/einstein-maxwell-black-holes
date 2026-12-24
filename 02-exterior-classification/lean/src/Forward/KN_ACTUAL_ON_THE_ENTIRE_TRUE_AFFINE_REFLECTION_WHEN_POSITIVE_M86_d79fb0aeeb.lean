import integration_tod3.StationaryActualOrientedPhysicalBox

namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H:ClassificationInput (M:=M) (S:=S)} {p:H.outside}

theorem kn_actual_one_physical_orientation_sign_at_the_center_already_fixes_every_other_point_of_the_original_stationary_box_without_relabeling_a_single_spatial_or_clock_coordinate
    (W:ActualAffinePhysicalBox H p) (o:ActualOrientationOn H.outside):
    let G:=fun z=>o.sign p.val (W.coordinates z)*(actualChartJacobian W.coordinates z).det
    let c:=actualAxisRepack.symm (0,W.q)
    (0<G c ↔ ∀z∈W.dom,0<G z) ∧ (G c<0 ↔ ∀z∈W.dom,G z<0):=by
  intro G c
  have geom:=actual_affineTimeCell_geometry W.q W.radius W.radius_pos
  have cc:c∈W.dom:=geom.2.2.1
  have ch:IsPreconnected W.dom:=geom.2.1.isPreconnected
  have gs:ContinuousOn G W.dom:=((o.continuous p.val).comp W.coordinates_smooth.continuousOn W.chart_original_domain).mul
    (actualMatrix_det_contDiffOn W.dom (actualChartJacobian W.coordinates)
      (actual_chartJacobian_smoothOn W.coordinates W.dom W.dom_open W.coordinates_smooth)).continuousOn
  have no(z:SpaceTimeModel) (hz:z∈W.dom):G z≠0:=by
    have sign:=o.sign_unit p.val _ (W.chart_original_domain hz).1 (W.chart_original_domain hz).2
    have j:(actualChartJacobian W.coordinates z).det≠0:=isUnit_iff_ne_zero.mp (W.unit z hz)
    change o.sign p.val (W.coordinates z)*(actualChartJacobian W.coordinates z).det≠0
    apply mul_ne_zero _ j
    rcases sign with h|h <;> rw [h] <;> norm_num
  constructor
  · refine ⟨?_,fun h=>h c cc⟩
    intro h z hz
    by_contra! neg
    obtain ⟨w,hw,zero⟩:=ch.intermediate_value hz cc gs (show (0:ℝ)∈Icc (G z) (G c) from ⟨neg,h.le⟩)
    exact no w hw zero
  · refine ⟨?_,fun h=>h c cc⟩
    intro h z hz
    by_contra! pos
    obtain ⟨w,hw,zero⟩:=ch.intermediate_value cc hz gs (show (0:ℝ)∈Icc (G c) (G z) from ⟨h.le,pos⟩)
    exact no w hw zero

end
end EMClassification.Tod3.ChartCovariance
#print axioms EMClassification.Tod3.ChartCovariance.kn_actual_one_physical_orientation_sign_at_the_center_already_fixes_every_other_point_of_the_original_stationary_box_without_relabeling_a_single_spatial_or_clock_coordinate
