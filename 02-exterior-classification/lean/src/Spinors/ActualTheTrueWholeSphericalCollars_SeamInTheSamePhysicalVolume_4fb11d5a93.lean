import integration_tod3.SpinActualPhysicalReflectionVolume
import integration_tod3.RestNewtonActualRadialMoments

/-! The entire real spherical collar fits in one punctured Cartesian
chart. Its compact wall needs no separate surface measure: the unit
sphere has zero ordinary three-volume, and each genuine chart uses
the actual written metric density. This also works for any
finite collection of the genuine old compact collars. -/
namespace EMClassification.Tod3.SpinEnd
open Set Function Metric MeasureTheory SpinClifford Tod4
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9300000

theorem actual_spin_the_whole_unit_sphere_of_one_native_annular_chart_has_zero_cartesian_three_volume :
    (volume : Measure SpaceModel) (sphere 0 1)=0 := by
  have f : (volume : Measure SpaceModel) (ball 0 1)≠⊤ := by
    rw [EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one,one_pow,one_mul]
    exact ENNReal.ofReal_ne_top
  rw [←Metric.closedBall_sdiff_ball,measure_sdiff Metric.ball_subset_closedBall
    Metric.isOpen_ball.measurableSet.nullMeasurableSet f,
    EuclideanSpace.volume_closedBall_fin_three,EuclideanSpace.volume_ball_fin_three,tsub_self]

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M]

theorem actual_spin_the_whole_spherical_wall_has_zero_volume_in_its_own_native_metric_chart
    (A : ActualSpatialMetricAtlas M) (p : M) {B : Set M} (Bm : MeasurableSet B)
    (inChart : B⊆(A.chart p).source) (onSphere : (A.chart p) '' B⊆sphere 0 1) :
    A.volume B=0 := by
  rw [A.actual_spatial_volume_read_in_writing p Bm inChart]
  exact withDensity_absolutelyContinuous _ _ (measure_mono_null onSphere
    actual_spin_the_whole_unit_sphere_of_one_native_annular_chart_has_zero_cartesian_three_volume)

theorem actual_spin_finitely_many_true_native_annular_charts_pay_the_same_compact_signed_seam_nullness
    (A : ActualSpatialMetricAtlas M) {L : Type*} [Fintype L]
    (s : M→ℝ) (sc : Continuous s) (p : L→M)
    (cover : {x : M | s x=0}⊆⋃ i,(A.chart (p i)).source)
    (sphere : ∀ i x,x∈(A.chart (p i)).source→s x=0→A.chart (p i) x∈Metric.sphere 0 1) :
    A.volume {x : M | s x=0}=0 := by
  let Z := {x : M | s x=0}
  let B := fun i=>(A.chart (p i)).source∩Z
  have C : Z⊆⋃ i,B i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hx)
    exact mem_iUnion.mpr ⟨i,hi,hx⟩
  have Zm : MeasurableSet Z := (isClosed_eq sc continuous_const).measurableSet
  have n (i : L) : A.volume (B i)=0 := by
    refine actual_spin_the_whole_spherical_wall_has_zero_volume_in_its_own_native_metric_chart
      A (p i) ((A.chart (p i)).open_source.measurableSet.inter Zm) inter_subset_left ?_
    rintro _ ⟨x,hx,rfl⟩
    exact sphere i x hx.1 hx.2
  have T : A.volume Z≤0 := by
    refine (measure_mono C).trans ?_
    simpa only [n,tsum_zero] using measure_iUnion_le (μ:=A.volume) B
  exact le_antisymm T bot_le

#print axioms actual_spin_the_whole_unit_sphere_of_one_native_annular_chart_has_zero_cartesian_three_volume
#print axioms actual_spin_the_whole_spherical_wall_has_zero_volume_in_its_own_native_metric_chart
#print axioms actual_spin_finitely_many_true_native_annular_charts_pay_the_same_compact_signed_seam_nullness
end
end EMClassification.Tod3.SpinEnd