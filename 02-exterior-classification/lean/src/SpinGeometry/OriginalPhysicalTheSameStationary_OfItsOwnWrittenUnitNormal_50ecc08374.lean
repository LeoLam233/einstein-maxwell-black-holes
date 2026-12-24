import integration_tod3.RestActualMaximalStationaryAllLeaves
import integration_tod3.RestActualNativeSameClockNormal

/-! The stationary Euler flux and the actual normal divergence have the
same zero, with the positive volume in the very same written metric.
The comparison also applies after a genuine spatial transition that
preserves this time coordinate. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000

theorem the_same_stationary_zero_slope_flux_equals_its_native_normal_divergence_times_physical_volume
    (G : Cov2) (U : Set SpaceTimeModel) (Uo : IsOpen U)
    (Gsm : ∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) U)
    (sym : ∀ y,(G y).transpose=G y) (neg : ∀ y∈U,(G y).det<0)
    (spatial : ∀ y∈U,0<(restMassPhysicalSpatialBlock G y).det)
    (stationary : ∀ y∈U,∀ t : ℝ,G (y+t • eAxis 0)=G y)
    (x : SpaceModel) (hx : restTimeWrittenSlice 0 x∈U) :
    let z := restTimeWrittenSlice 0 x
    chartVectorDivergence G (restMassTrueGraphNormal G) z =
      (∑ i : Ix3,normCutSpatialPartial
        (fun y=>stationaryGraphSpatialFlux G 0 (restTimeWrittenSlice 0 y) i) x i) /
        chartVolumeDensity G z := by
  let z := restTimeWrittenSlice 0 x
  let p : GraphSlopeField := 0
  change chartVectorDivergence G (restMassTrueGraphNormal G) z=_
  have Gjet : MetricJetAt G z := fun i j=>
    ((Gsm i j z hx).contDiffAt (Uo.mem_nhds hx)).differentiableAt (by simp)
  have Ijet : MetricJetAt (fun y=>(G y)⁻¹) z := fun i j=>
    (((actualMatrix_inverse_coefficient_contDiffOn U G Gsm
      (fun y hy=>(neg y hy).ne) i j) z hx).contDiffAt (Uo.mem_nhds hx)).differentiableAt (by simp)
  have hp : 0<stationaryGraphPressure G p z := by
    unfold p stationaryGraphPressure
    simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,sub_zero,add_zero,zero_sub]
    exact neg_pos.mpr (rest_mass_true_graph_inverse_time_negative G z (neg z hx) (spatial z hx))
  have hTime : ∀ᶠ t : ℝ in 𝓝 0, G (normChartLine z (eAxis 0) t)=G z ∧
      p (normChartLine z (eAxis 0) t)=p z :=
    Filter.Eventually.of_forall (fun t=>⟨stationary z hx t,rfl⟩)
  have MC := stationaryGraphMeanCurvature_reads_actual_spatialDiv G p z Gjet (sym z) (neg z hx)
    Ijet (fun _=>differentiableAt_const _) hp hTime
  have D (i : Ix3) : chartPartial (fun y=>stationaryGraphSpatialFlux G p y i) z i.succ =
      normCutSpatialPartial (fun y=>stationaryGraphSpatialFlux G p (restTimeWrittenSlice 0 y) i) x i := by
    let q := fun y=>stationaryGraphSpatialFlux G p y i
    have qd : DifferentiableAt ℝ q z :=
      (((rest_mass_actual_zero_slope_flux_smooth G U Gsm neg spatial i) z hx).contDiffAt
        (Uo.mem_nhds hx)).differentiableAt (by simp)
    have C := qd.hasFDerivAt.comp x (rest_time_written_slice_hasFDerivAt 0 x)
    change fderiv ℝ q z (eAxis i.succ)=fderiv ℝ (q ∘ restTimeWrittenSlice 0) x (endUnitAxis i)
    rw [C.fderiv]
    change _=fderiv ℝ q z (restSpatialToSpaceTime (endUnitAxis i))
    rw [rest_spatial_to_true_axes]
  rw [rest_mass_true_adapted_normal_is_zero_slope_normal G]
  change chartVectorDivergence G (stationaryGraphNormalCoord G p) z=_
  rw [MC]
  simp_rw [D]
  rfl

theorem the_same_time_preserving_true_metric_rechart_keeps_the_geometric_normal_divergence
    (G H : Cov2) (f : SpaceTimeModel→SpaceTimeModel) (U V : Set SpaceTimeModel)
    (Uo : IsOpen U) (Vo : IsOpen V)
    (fC : ContDiffOn ℝ ∞ f U) (fV : MapsTo f U V)
    (clock : ∀ z : SpaceTimeModel,f z 0=z 0)
    (gC : ∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U)
    (hC : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) V)
    (gS : ∀ z,(G z).transpose=G z) (hS : ∀ z,(H z).transpose=H z)
    (gD : ∀ z∈U,(G z).det<0) (hD : ∀ z∈V,(H z).det<0)
    (gp : ∀ z∈U,0<(restMassPhysicalSpatialBlock G z).det)
    (hp : ∀ z∈V,0<(restMassPhysicalSpatialBlock H z).det)
    (pull : EqOn G (actualCoordinatePull f H) U)
    (x : SpaceTimeModel) (hx : x∈U) :
    chartVectorDivergence H (restMassTrueGraphNormal H) (f x)=
      chartVectorDivergence G (restMassTrueGraphNormal G) x := by
  let n := restMassTrueGraphNormal G
  let m := restMassTrueGraphNormal H
  have gnd : ∀ z∈U,(G z).det≠0 := fun z hz=>(gD z hz).ne
  have hnd : ∀ z∈V,(H z).det≠0 := fun z hz=>(hD z hz).ne
  have K (y : SpaceTimeModel) (hy : y∈U) : MetricConnectionAt G y :=
    actual_genericChartMetricConnectionAt G U Uo gC
      (fun z i j=>congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A j i) (gS z)) gnd y hy
  have K' (y : SpaceTimeModel) (hy : y∈V) : MetricConnectionAt H y :=
    actual_genericChartMetricConnectionAt H V Vo hC
      (fun z i j=>congrArg (fun A : Matrix Ix4 Ix4 ℝ=>A j i) (hS z)) hnd y hy
  have field : m ∘ f =ᶠ[𝓝 x] (fun y=>fderiv ℝ f y (n y)) := by
    filter_upwards [Uo.eventually_mem hx] with y hy
    have d := ((fC y hy).contDiffAt (Uo.mem_nhds hy)).differentiableAt (by simp)
    have onto := rest_mass_actual_lorentz_pull_forces_actual_coordinate_surjectivity H G f y
      d (pull hy) (gnd y hy)
    have same (a b : SpaceTimeModel) :
        chartB H (f y) (fderiv ℝ f y a) (fderiv ℝ f y b)=chartB G y a b := by
      rw [←rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots f H y d a b]
      simp only [chartB_eval]
      rw [pull hy]
    have clk := rest_mass_actual_first_slot_of_same_clock_jacobian f y d
      (Filter.Eventually.of_forall clock)
    exact (rest_mass_actual_same_clock_normal_and_lapse_covary G H y (f y)
      (fderiv ℝ f y) onto same clk (K y hy) (K' (f y) (fV hy))
      (gD y hy) (hD (f y) (fV hy)) (gp y hy) (hp (f y) (fV hy))).2
  obtain ⟨conn,J,hJ⟩ := rest_mass_actual_regular_metric_pull_has_true_connection_map G H f U V Uo Vo
    fC fV gC hC gS hS gnd hnd pull x hx
  have d : ContDiffAt ℝ (1+1) f x :=
    ((fC x hx).contDiffAt (Uo.mem_nhds hx)).of_le (by simp)
  have nC := (rest_mass_true_graph_lapse_and_normal_smooth G U gC gD gp).2
  have mC := (rest_mass_true_graph_lapse_and_normal_smooth H V hC hD hp).2
  exact chartVectorDivergence_rechart d conn
    (((nC x hx).contDiffAt (Uo.mem_nhds hx)).differentiableAt (by simp))
    (((mC (f x) (fV hx)).contDiffAt (Vo.mem_nhds (fV hx))).differentiableAt (by simp))
    field J hJ

#print axioms the_same_stationary_zero_slope_flux_equals_its_native_normal_divergence_times_physical_volume
#print axioms the_same_time_preserving_true_metric_rechart_keeps_the_geometric_normal_divergence
end
end EMClassification.Tod3.RestHarmonic
