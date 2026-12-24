import integration_tod3.RestActualOneEndKomarStokes
import integration_tod3.RestActualSpatialClosedTwoVector
import integration_tod3.RestActualKomarWrittenTransport

/-! C30R empty-inner-end Komar step. The true cohomological
integral is evaluated on the same oriented physical atlas
as the original corrected Komar form at infinity. Compatibility of
the end chart with that actual original form is the only local
gluing datum; no zero flux is assumed. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric MeasureTheory Function Tod4 SpinClifford Recovery RestNewton Matrix
open scoped Topology BigOperators Matrix ContDiff Manifold
noncomputable section
set_option autoImplicit false

theorem rest_mass_no_inner_same_physical_Komar_forces_same_ADM_zero
    {V : Set SpaceTimeModel} {C : RestActualStationaryChart V} {τ S : ℝ}
    (L : RestActualCriticalPhysicalData C τ S)
    (tail : ∀ x : SpaceModel,S<‖x‖→ restTimeWrittenSlice τ x∈V)
    (M : ℝ) (adm : Tendsto (normOriginalADMSphereMass (normActualMetricOnRestCut C τ)) atTop (𝓝 M))
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] [SecondCountableTopology Y] [T2Space Y] [NormalSpace Y]
    [SigmaCompactSpace Y] [LocallyCompactSpace Y] [ChartedSpace SpaceModel Y] [IsManifold CutModel ∞ Y]
    (A : ActualSpatialMetricAtlas Y) (B : RestActualSpatialClosedOrientedTwo A)
    (p : Y) (smooth : ∀ q x,x∈(A.chart q).source∩(A.chart p).source→
      ContDiffAt ℝ ∞ (A.transition q p) (A.chart q x))
    (chartInverse : ∀ q,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart q).symm (A.chart q).target)
    (endChart : restActualExteriorOpen S⊆(A.chart p).target)
    (tailClosed : ∀ r>S,IsClosed {x : Y | x∈(A.chart p).source ∧ r≤‖A.chart p x‖})
    (noInner : ∀ r>S,IsCompact {x : Y | ¬ (x∈(A.chart p).source ∧ r<‖A.chart p x‖)})
    (same : let H := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
      ∀ y∈(A.chart p).target, B.sign p y=C.orientation ∧
        ∀ i j : Ix3,B.form p y i j=H (restTimeWrittenSlice τ y) i.succ j.succ) : M=0 := by
  let H := restActualWrittenCorrectedKomarIm C.metric C.faraday C.electric C.magnetic C.orientation
  let J := restActualCyclicCutCurrent H τ C.orientation
  let W := B.divergenceFree
  have jc (i : Ix3) : ContinuousOn (J i) (restActualExteriorOpen S) := by
    have hc (a b : Ix4) : ContinuousOn (fun x=>C.orientation*H (restTimeWrittenSlice τ x) a b)
        (restActualExteriorOpen S) :=
      continuousOn_const.mul ((rest_actual_written_Komar_smooth C a b).continuousOn.comp
        ((contDiff_const.add restSpatialToSpaceTime.contDiff : ContDiff ℝ ∞
          (restTimeWrittenSlice τ)).continuous.continuousOn) tail)
    fin_cases i
    · exact hc 2 3
    · exact hc 3 1
    · exact hc 1 2
  have read (y : SpaceModel) (hy : y∈(A.chart p).target) (i : Ix3) :
      J i y=actualHorizontalChartDensity (A.metric p) y*W.vector p y i := by
    have D : 0<actualHorizontalChartDensity (A.metric p) y :=
      Real.sqrt_pos.mpr (A.metricPositive p y hy)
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
  have K : (fun r=>∫ n : GraphUnitSphere,restActualPhysicalOrientedFarDensity H τ C.orientation r n
      ∂(volume : Measure SpaceModel).toSphere)=ᶠ[atTop](fun _=>(0:ℝ)) := by
    filter_upwards [eventually_gt_atTop S,eventually_gt_atTop (0:ℝ)] with r hr rp
    have Z := rest_actual_true_closed_current_no_inner_ends_zero_outer_flux W p smooth
      (rest_actual_native_global_cutoffs_compatible A chartInverse) S r hr rp J jc endChart
      (tailClosed r hr) (fun b hb=>noInner b (hr.trans hb)) read (fun _=>rfl)
    have E := funext (rest_actual_paired_spherical_density_is_normal_flux H τ C.orientation r)
    change (∫ n : GraphUnitSphere,restActualPhysicalOrientedFarDensity H τ C.orientation r n
      ∂(volume : Measure SpaceModel).toSphere)=0
    rw [E]
    exact Z
  have Z := tendsto_nhds_unique (T.congr' K) (tendsto_const_nhds (x:=0))
  exact (mul_eq_zero.mp (neg_eq_zero.mp Z)).resolve_left (mul_ne_zero (by norm_num) Real.pi_pos.ne')

#print axioms rest_mass_no_inner_same_physical_Komar_forces_same_ADM_zero
end
end EMClassification.Tod3.RestHarmonic
