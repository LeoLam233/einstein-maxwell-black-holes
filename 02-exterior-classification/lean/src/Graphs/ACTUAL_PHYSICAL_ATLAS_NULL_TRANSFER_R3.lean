import integration_tod3.SpinActualSpatialVolumeAtlas
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Local physical volume on the compact filling is equivalent
to its actual chart Lebesgue measure. In particular L²
representatives read back from the coordinate equation agree
on overlaps in the original physical measure, and every
nonempty open overlap has strictly positive physical volume. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff ENNReal
noncomputable section

variable {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B]

theorem actualGraph_physical_atlas_chart_null_iff
    (A : ActualSpatialMetricAtlas B) (p : B) (S : Set B)
    (M : MeasurableSet S) (V : S⊆(A.chart p).source) :
    A.volume S=0 ↔ (volume : Measure SpaceModel) (A.chart p '' S)=0 := by
  let e := A.chart p
  let ρ := actualHorizontalChartDensity (A.metric p)
  let T := e '' S
  let ν : Measure SpaceModel := volume
  have Tm : MeasurableSet T := nullArea_regular_image_borel e M V
  have To : T⊆e.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (V hx)
  have H := congrArg (fun μ : Measure B=>μ S) (A.volume_read p)
  rw [Measure.restrict_apply M,Measure.restrict_apply M,inter_eq_self_of_subset_left V] at H
  rw [H]
  unfold ActualSpatialMetricAtlas.chartVolume
  rw [nullAreaWrittenChartMeasure_apply e p ν ρ M,inter_eq_self_of_subset_left V,withDensity_apply _ Tm]
  have C : AEMeasurable (fun y=>ENNReal.ofReal (ρ y)) (ν.restrict T) :=
    (((A.chartDensity_continuousOn p).mono To).aemeasurable Tm).ennreal_ofReal
  constructor
  · intro h
    have hZ := (lintegral_eq_zero_iff' C).mp h
    have F : ∀ᵐ y ∂ν.restrict T,False := by
      filter_upwards [ae_restrict_mem Tm,hZ] with y hy z
      have hp : 0<ρ y := Real.sqrt_pos.mpr (A.metricPositive p y (To hy))
      exact ((ENNReal.ofReal_pos.mpr hp).ne') z
    rw [ae_iff] at F
    simpa only [not_false_eq_true,Set.ofPred_true,Measure.restrict_apply_univ] using F
  · intro h
    have E : ν.restrict T=0 := Measure.restrict_eq_zero.mpr h
    rw [E,lintegral_zero_measure]

theorem actualGraph_physical_atlas_open_positive
    (A : ActualSpatialMetricAtlas B) (S : Set B) (O : IsOpen S) (n : S.Nonempty) :
    0<A.volume S := by
  obtain ⟨x,hx⟩ := n
  let e := A.chart x
  let W := S∩e.source
  have Wo : IsOpen W := O.inter e.open_source
  have We : IsOpen (e '' W) := e.isOpen_image_of_subset_source Wo inter_subset_right
  have Wx : x∈W := ⟨hx,A.memSource x⟩
  have p : 0<(volume : Measure SpaceModel) (e '' W) := We.measure_pos volume ⟨e x,x,Wx,rfl⟩
  have wol : A.volume W≠0 := fun hz=>p.ne' ((actualGraph_physical_atlas_chart_null_iff
    A x W Wo.measurableSet inter_subset_right).mp hz)
  exact (pos_iff_ne_zero.mpr wol).trans_le (measure_mono inter_subset_left)

theorem actualGraph_physical_atlas_ae_equal_from_same_chart
    (A : ActualSpatialMetricAtlas B) (p : B) (O : Set B) (o : MeasurableSet O)
    (S : O⊆(A.chart p).source) (u v : B→ℝ) (uM : Measurable u) (vM : Measurable v)
    (eq : (u∘(A.chart p).symm)=ᵐ[(volume : Measure SpaceModel).restrict (A.chart p '' O)]
      (v∘(A.chart p).symm)) :
    u=ᵐ[A.volume.restrict O] v := by
  let e := A.chart p
  let N := O ∩ {y | u y≠v y}
  have b : MeasurableSet {y | u y≠v y} := (measurableSet_eq_fun uM vM).compl
  have Nm : MeasurableSet N := o.inter b
  have NV : N⊆e.source := inter_subset_left.trans S
  have eqZ : (volume : Measure SpaceModel).restrict (e '' O)
      {y | ¬ ((u∘e.symm) y=(v∘e.symm) y)}=0 := ae_iff.mp eq
  have nZ : (volume : Measure SpaceModel) (e '' N)=0 := by
    have R : (volume : Measure SpaceModel).restrict (e '' O) (e '' N)=volume (e '' N) := by
      rw [Measure.restrict_apply (nullArea_regular_image_borel e Nm NV),
        inter_eq_self_of_subset_left (image_mono inter_subset_left)]
    rw [←R]
    apply measure_mono_null _ eqZ
    rintro _ ⟨x,hx,rfl⟩
    change u (e.symm (e x))≠v (e.symm (e x))
    rw [e.left_inv (NV hx)]
    exact hx.2
  have Z := (actualGraph_physical_atlas_chart_null_iff A p N Nm NV).mpr nZ
  apply ae_iff.mpr
  rw [Measure.restrict_apply b,inter_comm]
  exact Z

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_physical_atlas_chart_null_iff
#print axioms EMClassification.Tod4.actualGraph_physical_atlas_open_positive
#print axioms EMClassification.Tod4.actualGraph_physical_atlas_ae_equal_from_same_chart
