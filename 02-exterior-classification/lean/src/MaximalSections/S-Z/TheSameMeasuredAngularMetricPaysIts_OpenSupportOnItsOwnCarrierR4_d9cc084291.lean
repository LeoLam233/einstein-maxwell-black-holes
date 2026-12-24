import TOD4_CORNER_ACTUAL_LABEL_AREA_FROM_ORIGINAL_METRIC_R2
import Mathlib.MeasureTheory.Measure.OpenPos

namespace EMClassification.Tod4
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The same native angular measure, restricted to one true coordinate
room, has exactly the physical density and no mass outside its target.
Only the Borel extension of the existing physical coordinate is used. -/
theorem c30rTod5_the_original_angular_metric_measure_has_its_literal_local_written_density
    (A : ActualOriginalAngleMetricAtlas Y) (μ : Measure Y)
    (read : ∀ i,μ.restrict (A.chart i).source=(A.localMeasure i).restrict (A.chart i).source)
    (i : Y) :
    let e := A.chart i
    let w := fun z=>ENNReal.ofReal (A.realDensity i z)
    Measure.map (nullAreaChartExtension e.symm (e i)) (μ.restrict e.source)=
      ((volume : Measure LabelPlane).withDensity w).restrict e.target := by
  classical
  intro e w
  let f := nullAreaChartExtension e.symm (e i)
  have ff (y : Y) (Y : y∈e.source) : f y=e y := by
    change nullAreaChartExtension e.symm (e i) y=e y
    unfold nullAreaChartExtension
    exact piecewise_eq_of_mem e.source (fun z => e z) (fun _ => e i) Y
  have F : Measurable f := nullAreaChartExtension_measurable e.symm (e i)
  ext T Tm
  change Measure.map f (μ.restrict e.source) T=_
  have S : MeasurableSet (f ⁻¹' T∩e.source) :=
    (Tm.preimage F).inter e.open_source.measurableSet
  rw [Measure.map_apply F Tm,read i,Measure.restrict_apply (Tm.preimage F),
    Measure.restrict_apply Tm]
  change A.localMeasure i (f ⁻¹' T∩e.source)=((volume : Measure LabelPlane).withDensity w) (T∩e.target)
  rw [ActualOriginalAngleMetricAtlas.localMeasure,nullAreaWrittenChartMeasure_apply _ _ _ _ S]
  have image : e '' ((f ⁻¹' T∩e.source)∩e.source)=T∩e.target := by
    ext z
    constructor
    · rintro ⟨y,⟨⟨Y,Ys⟩,_⟩,rfl⟩
      have h : f y∈T := Y
      rw [ff y Ys] at h
      exact ⟨h,e.map_source Ys⟩
    · rintro ⟨Z,Zt⟩
      have y : e.symm z∈e.source := e.map_target Zt
      refine ⟨e.symm z,⟨⟨?_,y⟩,y⟩,e.right_inv Zt⟩
      change f (e.symm z)∈T
      rwa [ff (e.symm z) y,e.right_inv Zt]
  rw [image]

/-- Positivity of the actual two-metric density on the true coordinate
targets makes that very same patched area positive on each nonempty
physical open room. This is the support needed to identify genuine
smooth representatives, not an independent choice of test measure. -/
theorem c30rTod5_the_one_original_angular_measure_is_positive_on_every_true_open_room_of_its_actual_metric_atlas
    (A : ActualOriginalAngleMetricAtlas Y) (μ : Measure Y)
    (read : ∀ i,μ.restrict (A.chart i).source=(A.localMeasure i).restrict (A.chart i).source)
    (density : ∀ i z,z∈(A.chart i).target→0<A.realDensity i z) :
    ∀ U : Set Y,IsOpen U→U.Nonempty→0<μ U := by
  intro U Uo U0
  obtain ⟨p,P⟩:=U0
  let e := A.chart p
  let W := e '' (U∩e.source)
  have wt : W⊆e.target := by rintro z ⟨y,Y,rfl⟩; exact e.map_source Y.2
  have Wo : IsOpen W := by
    have h : W=e.target∩e.symm ⁻¹' U := by
      ext z
      constructor
      · rintro ⟨y,⟨Y,S⟩,rfl⟩
        exact ⟨e.map_source S,by simpa only [mem_preimage,e.left_inv S] using Y⟩
      · rintro ⟨Z,T⟩
        exact ⟨e.symm z,⟨T,e.map_target Z⟩,e.right_inv Z⟩
    rw [h]
    exact e.continuousOn_symm.isOpen_inter_preimage e.open_target Uo
  have wN : W.Nonempty := ⟨e p,⟨p,⟨P,A.centered p⟩,rfl⟩⟩
  let d := fun z=>ENNReal.ofReal (A.realDensity p z)
  let ν : Measure LabelPlane := volume
  have dim : μ (U∩e.source)=(ν.withDensity d) W := by
    have h := congrArg (fun m:Measure Y=>m U) (read p)
    rw [Measure.restrict_apply Uo.measurableSet,Measure.restrict_apply Uo.measurableSet] at h
    change μ (U∩e.source)=A.localMeasure p (U∩e.source) at h
    rw [h,ActualOriginalAngleMetricAtlas.localMeasure,
      nullAreaWrittenChartMeasure_apply _ _ _ _ (Uo.measurableSet.inter e.open_source.measurableSet),
      inter_assoc,inter_self]
  have md : AEMeasurable d (ν.restrict W) :=
    ((ENNReal.continuous_ofReal.comp_continuousOn ((A.densityContinuous p).mono wt))).aemeasurable Wo.measurableSet
  have dne : ∀ᵐ z∂ν.restrict W,d z≠0 := by
    filter_upwards [ae_restrict_mem Wo.measurableSet] with z Wz
    exact (ENNReal.ofReal_pos.mpr (density p z (wt Wz))).ne'
  have ac := withDensity_absolutelyContinuous' md dne
  by_contra! neg
  have zero : μ U=0 := nonpos_iff_eq_zero.mp neg
  have zeroW : (ν.withDensity d) W=0 := by
    rw [←dim]
    exact measure_mono_null inter_subset_left zero
  have zeroDen : ((ν.restrict W).withDensity d) univ=0 := by
    rw [←restrict_withDensity Wo.measurableSet,Measure.restrict_apply MeasurableSet.univ,
      univ_inter,zeroW]
  have bad : ν W=0 := by
    have b : (ν.restrict W) univ=0 := ac zeroDen
    rwa [Measure.restrict_apply MeasurableSet.univ,univ_inter] at b
  have truth : 0<ν W :=
    Wo.measure_pos ν wN
  exact (ne_of_gt truth) bad

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_angular_metric_measure_has_its_literal_local_written_density
#print axioms EMClassification.Tod4.c30rTod5_the_one_original_angular_measure_is_positive_on_every_true_open_room_of_its_actual_metric_atlas