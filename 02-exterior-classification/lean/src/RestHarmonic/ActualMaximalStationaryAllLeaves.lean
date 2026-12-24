import integration_tod3.RestActualOriginalMaxGraphFluxPull
import integration_tod3.RestActualFoliationIntrinsicAcceleration

/-! Actual maximality propagates to every nearby stationary
translate. The one original graph flux residual is differentiated
on the actual spatial base, then read in each slice of the
same adapted metric. A second maximality or Jacobi premise is
therefore not needed. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem rest_mass_true_adapted_normal_is_zero_slope_normal (G : Cov2) :
    restMassTrueGraphNormal G=stationaryGraphNormalCoord G 0 := by
  funext z
  let q := (G z)⁻¹
  let N := restMassTrueGraphLapse G z
  have P : stationaryGraphPressure G 0 z= -(q 0 0) := by
    unfold stationaryGraphPressure
    simp [q]
  apply PiLp.ext
  intro i
  change (axisRead i) (∑ j : Ix4,(-N*q j 0) • eAxis j)=
    ((∑ j : Ix3,q i j.succ*0)-q i 0)/Real.sqrt (stationaryGraphPressure G 0 z)
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,mul_zero,Finset.sum_const_zero,zero_sub]
  rw [Finset.sum_eq_single i]
  · have H : (axisRead i) (eAxis i)=1 := by
      change (if i=i then (1:ℝ) else 0)=1
      simp
    rw [H,mul_one,P]
    unfold N restMassTrueGraphLapse q
    rw [div_eq_mul_inv]
    ring
  · intro j _ hj
    have H : (axisRead i) (eAxis j)=0 := by
      change (if i=j then (1:ℝ) else 0)=0
      exact ite_eq_right hj.symm
    rw [H,mul_zero]
  · simp

theorem rest_mass_actual_zero_slope_flux_smooth
    (G : Cov2) (U : Set SpaceTimeModel)
    (Gsm : ∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) U)
    (L : ∀ y∈U,(G y).det<0) (H : ∀ y∈U,0<(restMassPhysicalSpatialBlock G y).det)
    (i : Ix3) : ContDiffOn ℝ ∞ (fun y=>stationaryGraphSpatialFlux G 0 y i) U := by
  have ND := (rest_mass_true_graph_lapse_and_normal_smooth G U Gsm L H).2
  have D : ContDiffOn ℝ ∞ (chartVolumeDensity G) U := by
    have s := ((actualMatrix_det_contDiffOn U G Gsm).neg).sqrt (fun y hy=>(neg_pos.mpr (L y hy)).ne')
    exact s.congr (fun y hy=>by unfold chartVolumeDensity; rw [abs_of_neg (L y hy)])
  unfold stationaryGraphSpatialFlux
  rw [←rest_mass_true_adapted_normal_is_zero_slope_normal G]
  exact D.mul ((axisRead i.succ).contDiff.contDiffOn.comp ND (fun _ _=>Set.mem_univ _))

theorem rest_mass_actual_original_graph_maximal_residual_propagates_all_adjacent_leaves
    (G : Cov2) (U : Set SpaceTimeModel) (Uo : IsOpen U) (τ : ℝ)
    (Gsm : ∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) U)
    (sym : ∀ y,(G y).transpose=G y) (neg : ∀ y∈U,(G y).det<0)
    (spatial : ∀ y∈U,0<(restMassPhysicalSpatialBlock G y).det)
    (base : ∀ y∈U,restTimeWrittenSlice τ (restActualGraphProjection y)∈U)
    (stationary : ∀ y∈U,G y=G (restTimeWrittenSlice τ (restActualGraphProjection y)))
    (residual : ∀ x,restTimeWrittenSlice τ x∈U→
      (∑ i : Ix3,normCutSpatialPartial
        (fun z=>stationaryGraphSpatialFlux G 0 (restTimeWrittenSlice τ z) i) x i)=0) :
    ∀ y∈U,chartVectorDivergence G (restMassTrueGraphNormal G) y=0 := by
  intro y hy
  let P := restActualGraphProjection
  let Ts := restTimeWrittenSlice τ
  let p : GraphSlopeField := 0
  have hG : MetricJetAt G y := fun i j=>(((Gsm i j) y hy).contDiffAt (Uo.mem_nhds hy)).differentiableAt (by simp)
  have hInv : MetricJetAt (fun z=>(G z)⁻¹) y := fun i j=>
    (((actualMatrix_inverse_coefficient_contDiffOn U G Gsm
      (fun z hz=>(neg z hz).ne) i j) y hy).contDiffAt (Uo.mem_nhds hy)).differentiableAt (by simp)
  have hP : 0<stationaryGraphPressure G p y := by
    unfold stationaryGraphPressure p
    simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,sub_zero,add_zero,zero_sub]
    exact neg_pos.mpr (rest_mass_true_graph_inverse_time_negative G y (neg y hy) (spatial y hy))
  have timeMap : Tendsto (fun s : ℝ=>normChartLine y (eAxis 0) s) (𝓝 0) (𝓝 y) := by
    have k := ((hasDerivAt_id' (0:ℝ)).smul_const (eAxis 0)).const_add y
    have J := k.continuousAt.tendsto
    simpa only [id_eq,zero_smul,add_zero,normChartLine] using J
  have hTime : ∀ᶠ t : ℝ in 𝓝 0,G (normChartLine y (eAxis 0) t)=G y ∧
      p (normChartLine y (eAxis 0) t)=p y := by
    filter_upwards [timeMap.eventually (Uo.mem_nhds hy)] with t ht
    have z : P (normChartLine y (eAxis 0) t)=P y := by
      change P (y+t • eAxis 0)=P y
      rw [map_add,map_smul,show P (eAxis 0)=0 from rest_actual_graph_projection_axis0,smul_zero,add_zero]
    exact ⟨(stationary _ ht).trans ((congrArg (G ∘ Ts) z).trans (stationary y hy).symm),rfl⟩
  have MC := stationaryGraphMeanCurvature_reads_actual_spatialDiv G p y hG (sym y) (neg y hy)
    hInv (fun _=>differentiableAt_const _) hP hTime
  have D (i : Ix3) : chartPartial (fun z=>stationaryGraphSpatialFlux G p z i) y i.succ=
      normCutSpatialPartial (fun z=>stationaryGraphSpatialFlux G p (Ts z) i) (P y) i := by
    let q := fun z=>stationaryGraphSpatialFlux G p z i
    have Dq : DifferentiableAt ℝ q (Ts (P y)) := by
      have T := rest_mass_actual_zero_slope_flux_smooth G U Gsm neg spatial i
      exact ((T _ (base y hy)).contDiffAt (Uo.mem_nhds (base y hy))).differentiableAt (by simp)
    have L := (Dq.hasFDerivAt.comp (P y) (rest_time_written_slice_hasFDerivAt τ (P y))).comp y P.hasFDerivAt
    have J : q=ᶠ[𝓝 y](fun z=>q (Ts (P z))) := (Uo.eventually_mem hy).mono (fun z hz=>by
      have E : G z=G (Ts (P z)) := stationary z hz
      change chartVolumeDensity G z*stationaryGraphNormalCoord G p z i.succ=
        chartVolumeDensity G (Ts (P z))*stationaryGraphNormalCoord G p (Ts (P z)) i.succ
      unfold chartVolumeDensity stationaryGraphNormalCoord stationaryGraphPressure p
      simp [E])
    change fderiv ℝ q y (eAxis i.succ)=_
    rw [J.fderiv_eq]
    change fderiv ℝ ((q ∘ Ts) ∘ P) y (eAxis i.succ)=_
    rw [L.fderiv]
    change (fderiv ℝ q (Ts (P y))) (restSpatialToSpaceTime (P (eAxis i.succ)))=_
    rw [show P (eAxis i.succ)=endUnitAxis i from rest_actual_graph_projection_axes i]
    change _=(fderiv ℝ (q ∘ Ts) (P y)) (endUnitAxis i)
    rw [(Dq.hasFDerivAt.comp (P y) (rest_time_written_slice_hasFDerivAt τ (P y))).fderiv]
    rfl
  rw [rest_mass_true_adapted_normal_is_zero_slope_normal G]
  change chartVectorDivergence G (stationaryGraphNormalCoord G p) y=0
  rw [MC]
  simp_rw [D]
  rw [residual (P y) (base y hy),zero_div]

#print axioms rest_mass_true_adapted_normal_is_zero_slope_normal
#print axioms rest_mass_actual_zero_slope_flux_smooth
#print axioms rest_mass_actual_original_graph_maximal_residual_propagates_all_adjacent_leaves
end
end EMClassification.Tod3.RestHarmonic
