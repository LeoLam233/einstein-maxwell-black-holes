import C30RTod5TheSameOriginalStationaryStrictBarriersBoundTheEntireCompactPhysicalEndFromItsTrueReferenceRims

namespace EMClassification.Tod4
open Set Function Filter Matrix
open Tod3.SpinClifford
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false

/-- The physical representative of the very same local quotient chart
and its spacetime metric used for stationary comparison. The spatial
basis comes from fixing the written physical time at the event. -/
structure C30RTod5NativeStationaryComparisonRead (G : Cov2)
    (read : SpaceModel→SpaceTimeModel) (q : SpaceModel) where
  J : SpaceModel→L[ℝ]SpaceTimeModel
  derivative : HasFDerivAt read J q
  axes : ∀ i : Ix3,J (endUnitAxis i)=eAxis i.succ
  metric : MetricJetAt G (read q)
  inverse : MetricJetAt (fun y=>(G y)⁻¹) (read q)
  sym : (G (read q)).transpose=G (read q)
  det : (G (read q)).det<0

/-- An actual physically written graph in the same native clock;
the gradient of the original height is not an independent field.
The time-row cancellation is an explicit stationary germ. -/
structure C30RTod5NativeStationaryComparisonHeight
    (G : Cov2) (read : SpaceModel→SpaceTimeModel) (q : SpaceModel) (h : SpaceModel→ℝ) where
  p : GraphSlopeField
  slope : ∀ᶠ y in 𝓝 q,∀ j,p (read y) j=fderiv ℝ h y (endUnitAxis j)
  diff : ∀ j,DifferentiableAt ℝ (fun y=>p y j) (read q)
  pressure : 0<stationaryGraphPressure G p (read q)
  steady : ∀ᶠ t : ℝ in 𝓝 0,
    G (normChartLine (read q) (eAxis 0) t)=G (read q) ∧
    p (normChartLine (read q) (eAxis 0) t)=p (read q)

/-- The exact physical mean curvature is the divergence of the same
stationary comparison current divided by the genuine strictly
positive spacetime volume density. All derivatives are through the
same physical chart and the same actual height. -/
theorem c30rTod5_the_actual_weighted_stationary_comparison_divergence_is_the_true_four_dimensional_mean_times_its_own_volume
    (G : Cov2) (read : SpaceModel→SpaceTimeModel) (q : SpaceModel) (h : SpaceModel→ℝ)
    (R : C30RTod5NativeStationaryComparisonRead G read q)
    (P : C30RTod5NativeStationaryComparisonHeight G read q h) :
    c30rTod5StationaryGraphDivergenceInItsOwnRead G read h q =
      chartVectorDivergence G (stationaryGraphNormalCoord G P.p) (read q)*
        chartVolumeDensity G (read q) := by
  let f := fun (i : Ix3) (y : SpaceTimeModel) => stationaryGraphSpatialFlux G P.p y i
  let F := fun (i : Ix3) (y : SpaceModel) =>
    c30rTod5StationaryFluxOfReadSlope G read (y,fderiv ℝ h y) i
  have eq (i : Ix3) : F i =ᶠ[𝓝 q] f i ∘ read := by
    filter_upwards [P.slope] with y hy
    change chartVolumeDensity G (read y)*
        stationaryGraphNormalCoord G (fun _ j=>fderiv ℝ h y (endUnitAxis j)) (read y) i.succ =
      chartVolumeDensity G (read y)*stationaryGraphNormalCoord G P.p (read y) i.succ
    unfold stationaryGraphNormalCoord stationaryGraphPressure
    simp only [hy]
  have D (i : Ix3) : HasFDerivAt (F i) ((fderiv ℝ (f i) (read q)).comp R.J) q := by
    have fD : DifferentiableAt ℝ (f i) (read q) :=
      (chartVolume_differentiable G (read q) R.metric R.det).mul
        (stationaryGraphNormalCoord_differentiable G P.p (read q) R.inverse P.diff P.pressure i.succ)
    have fJ : HasFDerivAt (f i ∘ read) ((fderiv ℝ (f i) (read q)).comp R.J) q :=
      fD.hasFDerivAt.comp q R.derivative
    exact fJ.congr_of_eventuallyEq (eq i)
  have derivative (i : Ix3) :
      fderiv ℝ (F i) q (endUnitAxis i)=chartPartial (f i) (read q) i.succ := by
    rw [(D i).fderiv,ContinuousLinearMap.comp_apply,R.axes]
    rfl
  let flow : SpaceModel→SpaceModel := fun y=>c30rTod5StationaryFluxOfReadSlope G read (y,fderiv ℝ h y)
  have flowBasis : flow=(fun y=>∑ i : Ix3, F i y • endUnitAxis i) := by
    funext y
    exact (sum_smul_endUnitAxis (flow y)).symm
  have flowD : DifferentiableAt ℝ flow q := by
    rw [flowBasis]
    apply DifferentiableAt.fun_sum
    intro i _
    exact (D i).differentiableAt.smul_const (endUnitAxis i)
  have component (i : Ix3) :
      fderiv ℝ (F i) q (endUnitAxis i)=fderiv ℝ flow q (endUnitAxis i) i := by
    let pr : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3 => ℝ) i
    have c : HasFDerivAt (F i) (pr.comp (fderiv ℝ flow q)) q :=
      pr.hasFDerivAt.comp q flowD.hasFDerivAt
    rw [c.fderiv]
    rfl
  have scalar :
      chartVectorDivergence G (stationaryGraphNormalCoord G P.p) (read q) =
        (∑ i : Ix3,chartPartial (f i) (read q) i.succ)/chartVolumeDensity G (read q) :=
    stationaryGraphMeanCurvature_reads_actual_spatialDiv G P.p (read q) R.metric R.sym R.det
      R.inverse P.diff P.pressure P.steady
  have volume : 0<chartVolumeDensity G (read q) := by
    unfold chartVolumeDensity
    exact Real.sqrt_pos.2 (abs_pos.mpr R.det.ne)
  have sumRead : c30rTod5StationaryGraphDivergenceInItsOwnRead G read h q =
      ∑ i : Ix3,chartPartial (f i) (read q) i.succ := by
    unfold c30rTod5StationaryGraphDivergenceInItsOwnRead
    apply Finset.sum_congr rfl
    intro i _
    exact (component i).symm.trans (derivative i)
  rw [sumRead]
  exact ((eq_div_iff volume.ne').mp scalar).symm

/-- The physical strict barrier signs pass to the actual local
contact inequality. Lower and upper use the same volume and
reference chart, not an oddness assumption on the stationary shift. -/
theorem c30rTod5_the_two_true_physical_barrier_curvatures_order_the_original_three_stationary_contact_currents
    (G : Cov2) (read : SpaceModel→SpaceTimeModel) (q : SpaceModel) (u bLower bUpper : SpaceModel→ℝ)
    (R : C30RTod5NativeStationaryComparisonRead G read q)
    (U : C30RTod5NativeStationaryComparisonHeight G read q u)
    (L : C30RTod5NativeStationaryComparisonHeight G read q bLower)
    (B : C30RTod5NativeStationaryComparisonHeight G read q bUpper)
    (zero : chartVectorDivergence G (stationaryGraphNormalCoord G U.p) (read q)=0)
    (lower : 0<chartVectorDivergence G (stationaryGraphNormalCoord G L.p) (read q))
    (upper : chartVectorDivergence G (stationaryGraphNormalCoord G B.p) (read q)<0) :
    c30rTod5StationaryGraphDivergenceInItsOwnRead G read bUpper q <
      c30rTod5StationaryGraphDivergenceInItsOwnRead G read u q ∧
    c30rTod5StationaryGraphDivergenceInItsOwnRead G read u q <
      c30rTod5StationaryGraphDivergenceInItsOwnRead G read bLower q := by
  let F (h : SpaceModel→ℝ) (A : C30RTod5NativeStationaryComparisonHeight G read q h) :=
    c30rTod5_the_actual_weighted_stationary_comparison_divergence_is_the_true_four_dimensional_mean_times_its_own_volume
      G read q h R A
  rw [F bUpper B,F u U,F bLower L,zero,zero_mul]
  have V : 0<chartVolumeDensity G (read q) := by
    unfold chartVolumeDensity
    exact Real.sqrt_pos.2 (abs_pos.mpr R.det.ne)
  exact ⟨mul_neg_of_neg_of_pos upper V,mul_pos lower V⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_weighted_stationary_comparison_divergence_is_the_true_four_dimensional_mean_times_its_own_volume
#print axioms EMClassification.Tod4.c30rTod5_the_two_true_physical_barrier_curvatures_order_the_original_three_stationary_contact_currents