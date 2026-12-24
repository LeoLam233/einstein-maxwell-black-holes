import integration_tod3.RestActualNoInnerSameKomarMassZero
import integration_tod3.RestActualAtlasSameOuterFlux

/-! The physical Komar current on a no-inner section need agree
with the harmonic rest cut only on its actual selected far tail.
All compact-region pieces remain the same real globally closed
spatial form. No conditions on the old and new markings on the
compact core are required. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford Recovery RestNewton Matrix
open scoped Topology BigOperators Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem rest_mass_no_inner_true_Komar_tail_agreement_forces_same_ADM_zero
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖ → restTimeWrittenSlice τ x∈V)
    (M : ℝ) (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 M))
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] [SecondCountableTopology Y] [T2Space Y] [NormalSpace Y]
    [SigmaCompactSpace Y] [LocallyCompactSpace Y] [ChartedSpace SpaceModel Y] [IsManifold CutModel ∞ Y]
    (A : ActualSpatialMetricAtlas Y) (B : RestActualSpatialClosedOrientedTwo A)
    (p : Y) (smooth : ∀ q x,x∈(A.chart q).source∩(A.chart p).source→
      ContDiffAt ℝ ∞ (A.transition q p) (A.chart q x))
    (chartInverse : ∀ q,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart q).symm (A.chart q).target)
    (R : ℝ)
    (endChart : restActualExteriorOpen R⊆(A.chart p).target)
    (tailClosed : ∀ r>R,IsClosed {x : Y | x∈(A.chart p).source∧r≤‖A.chart p x‖})
    (noInner : ∀ r>R,IsCompact {x : Y | ¬ (x∈(A.chart p).source∧r<‖A.chart p x‖)})
    (same : let H := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
      ∀ y∈restActualExteriorOpen R, B.sign p y=C.orientation ∧
        ∀ i j : Ix3,B.form p y i j=H (restTimeWrittenSlice τ y) i.succ j.succ) : M=0 := by
  let H := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
  let J := restActualCyclicCutCurrent H τ C.orientation
  let W := B.divergenceFree
  let J₀ := fun (i : Ix3) (y : SpaceModel)=>actualHorizontalChartDensity (A.metric p) y*W.vector p y i
  have native (y : SpaceModel) (_ : y∈(A.chart p).target) (i : Ix3) :
      J₀ i y=actualHorizontalChartDensity (A.metric p) y*W.vector p y i := rfl
  have jc (i : Ix3) : ContinuousOn (J₀ i) (restActualExteriorOpen R) := by
    let P : SpaceModel→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Ix3=>ℝ) i
    have E : ContinuousOn (fun y=>W.vector p y i) (A.chart p).target :=
      ((contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : SpaceModel=>P) (A.chart p).target).clm_apply
        (W.smooth p)).continuousOn
    exact ((A.chartDensity_continuousOn p).mul E).mono endChart
  have read (y : SpaceModel) (hy : y∈restActualExteriorOpen R) (i : Ix3) : J i y=J₀ i y := by
    have D : 0<actualHorizontalChartDensity (A.metric p) y :=
      Real.sqrt_pos.mpr (A.metricPositive p y (endChart hy))
    have K : restActualSpatialCyclicDensity (B.form p y) i=
        restActualCyclicSpatial H (restTimeWrittenSlice τ y) i := by
      unfold restActualSpatialCyclicDensity
      fin_cases i <;> exact (same y hy).2 _ _
    change C.orientation*restActualCyclicSpatial H (restTimeWrittenSlice τ y) i=
      actualHorizontalChartDensity (A.metric p) y*(B.sign p y*
        restActualSpatialCyclicDensity (B.form p y) i/actualHorizontalChartDensity (A.metric p) y)
    rw [(same y hy).1,K]
    field_simp [D.ne']
  have T := rest_actual_corrected_Komar_same_ADM_exact_flux_at_infinity L tail M adm
  have I : restActualExteriorAngularFlux J=ᶠ[atTop](fun r=>∫ n : GraphUnitSphere,
      restActualPhysicalOrientedFarDensity H τ C.orientation r n ∂(volume : Measure SpaceModel).toSphere) :=
    Filter.Eventually.of_forall (fun r=>by
      change restActualExteriorAngularFlux J r=(∫ n : GraphUnitSphere,
        restActualPhysicalOrientedFarDensity H τ C.orientation r n ∂(volume : Measure SpaceModel).toSphere)
      exact congrArg (fun g : GraphUnitSphere→ℝ=>∫ n,g n ∂(volume : Measure SpaceModel).toSphere)
        (funext (rest_actual_paired_spherical_density_is_normal_flux H τ C.orientation r)).symm)
  have T' := T.congr' I.symm
  have U := T'.congr' (rest_mass_actual_spherical_flux_respects_eventual_end_chart J J₀ R read)
  have Jzero : restActualExteriorAngularFlux J₀=ᶠ[atTop](fun _=>(0:ℝ)) := by
    filter_upwards [eventually_gt_atTop R,eventually_gt_atTop (0:ℝ)] with r hr rp
    exact rest_actual_true_closed_current_no_inner_ends_zero_outer_flux W p smooth
      (rest_actual_native_global_cutoffs_compatible A chartInverse) R r hr rp J₀ jc endChart
      (tailClosed r hr) (fun b hb=>noInner b (hr.trans hb)) native (fun _=>rfl)
  have Z := tendsto_nhds_unique (U.congr' Jzero) (tendsto_const_nhds (x:=0))
  exact (mul_eq_zero.mp (neg_eq_zero.mp Z)).resolve_left (mul_ne_zero (by norm_num) Real.pi_pos.ne')

#print axioms rest_mass_no_inner_true_Komar_tail_agreement_forces_same_ADM_zero
end
end EMClassification.Tod3.RestHarmonic
