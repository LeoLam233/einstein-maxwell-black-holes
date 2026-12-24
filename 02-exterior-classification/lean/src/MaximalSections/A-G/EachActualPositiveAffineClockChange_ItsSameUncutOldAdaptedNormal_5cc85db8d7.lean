import C30RSeatSpin.OriginalPhysicalTheSameUnitGraphNormalIsTransportedByThePositiveRescaleOfItsTrueConormalR2
import C30RSeatSpin.OriginalPhysicalTheSameStationaryMaximalFluxIsExactlyTheDivergenceOfItsOwnWrittenUnitNormal

/-! Positively rescaling the time coordinate of a real adapted room
preserves the divergence of its geometric unit normal. The two metrics
are actual coordinate pullbacks, and the normal is computed from each
metric rather than entered as an auxiliary field. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem the_same_actual_adapted_metric_under_positive_clock_rescale_has_the_same_native_normal_divergence
    (G H : Cov2) (J : SpaceTimeModel →L[ℝ] SpaceTimeModel) (U V : Set SpaceTimeModel)
    (Uo : IsOpen U) (Vo : IsOpen V) (JV : MapsTo J U V)
    (c : ℝ) (cp : 0 < c) (time : ∀ v : SpaceTimeModel, J v 0 = c*v 0)
    (gC : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U)
    (hC : ∀ i j, ContDiffOn ℝ ∞ (fun z => H z i j) V)
    (gS : ∀ z, (G z).transpose = G z) (hS : ∀ z, (H z).transpose = H z)
    (gD : ∀ z∈U, (G z).det < 0) (hD : ∀ z∈V, (H z).det < 0)
    (gp : ∀ z∈U, 0 < (restMassPhysicalSpatialBlock G z).det)
    (hp : ∀ z∈V, 0 < (restMassPhysicalSpatialBlock H z).det)
    (pull : EqOn G (actualCoordinatePull J H) U)
    (x : SpaceTimeModel) (hx : x∈U) :
    chartVectorDivergence H (restMassTrueGraphNormal H) (J x) =
      chartVectorDivergence G (restMassTrueGraphNormal G) x := by
  let n := restMassTrueGraphNormal G
  let m := restMassTrueGraphNormal H
  have gnd : ∀ z∈U, (G z).det ≠ 0 := fun z hz => (gD z hz).ne
  have hnd : ∀ z∈V, (H z).det ≠ 0 := fun z hz => (hD z hz).ne
  have K (y : SpaceTimeModel) (hy : y∈U) : MetricConnectionAt G y :=
    actual_genericChartMetricConnectionAt G U Uo gC
      (fun z i j => congrArg (fun A : Matrix Ix4 Ix4 ℝ => A j i) (gS z)) gnd y hy
  have L (y : SpaceTimeModel) (hy : y∈V) : MetricConnectionAt H y :=
    actual_genericChartMetricConnectionAt H V Vo hC
      (fun z i j => congrArg (fun A : Matrix Ix4 Ix4 ℝ => A j i) (hS z)) hnd y hy
  have field : m ∘ J =ᶠ[𝓝 x] (fun y => fderiv ℝ J y (n y)) := by
    filter_upwards [Uo.eventually_mem hx] with y hy
    have fv : J y ∈ V := JV hy
    have der : fderiv ℝ J y = J := J.fderiv
    have onto := rest_mass_actual_lorentz_pull_forces_actual_coordinate_surjectivity H G J y
      J.differentiableAt (pull hy) (gnd y hy)
    rw [der] at onto
    have iso (a b : SpaceTimeModel) : chartB H (J y) (J a) (J b) = chartB G y a b := by
      have g := rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots J H y J.differentiableAt a b
      rw [der] at g
      have same : chartB (actualCoordinatePull J H) y a b = chartB G y a b := by
        simp only [chartB_eval]
        rw [pull hy]
      exact g.symm.trans same
    obtain ⟨N0,_,un,low⟩ := rest_mass_true_graph_normal_really_future_and_unit G y (K y hy) (gD y hy) (gp y hy)
    obtain ⟨M0,_,um,lom⟩ := rest_mass_true_graph_normal_really_future_and_unit H (J y) (L (J y) fv) (hD (J y) fv) (hp (J y) fv)
    have pair := the_same_written_unit_normal_is_transported_by_a_positive_rescaling_of_its_true_conormal
      G H y (J y) J onto iso (L (J y) fv).symm (isUnit_iff_ne_zero.mpr (hnd (J y) fv))
      (axisRead 0) (axisRead 0) c (restMassTrueGraphLapse G y) (restMassTrueGraphLapse H (J y)) cp N0 M0 time
      (n y) (m (J y)) un um
      (fun v => rest_mass_foliation_normal_covector_reads_time G n (restMassTrueGraphLapse G) y v low)
      (fun v => rest_mass_foliation_normal_covector_reads_time H m (restMassTrueGraphLapse H) (J y) v lom)
    change m (J y) = fderiv ℝ J y (n y)
    rw [der, pair.1]
  obtain ⟨conn,T,hT⟩ := rest_mass_actual_regular_metric_pull_has_true_connection_map G H J U V Uo Vo
    J.contDiff.contDiffOn JV gC hC gS hS gnd hnd pull x hx
  have nC := (rest_mass_true_graph_lapse_and_normal_smooth G U gC gD gp).2
  have mC := (rest_mass_true_graph_lapse_and_normal_smooth H V hC hD hp).2
  exact chartVectorDivergence_rechart J.contDiff.contDiffAt conn
    (((nC x hx).contDiffAt (Uo.mem_nhds hx)).differentiableAt (by simp))
    (((mC (J x) (JV hx)).contDiffAt (Vo.mem_nhds (JV hx))).differentiableAt (by simp))
    field T hT

end
end EMClassification.Tod3.RestHarmonic

#print axioms EMClassification.Tod3.RestHarmonic.the_same_actual_adapted_metric_under_positive_clock_rescale_has_the_same_native_normal_divergence
