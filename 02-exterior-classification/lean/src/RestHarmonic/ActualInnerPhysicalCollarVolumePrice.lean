import integration_tod3.RestActualInnerSameChartFubini
import integration_tod3.RestActualMassPositiveAtlas

/-! Quantitative measure price for a registered inner collar. The
volume is exactly the same atlas determinant volume as the original
graph energy. A product coordinate slab has a factor of its true
radial length; no spacetime slice or surrogate measure is introduced. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function MeasureTheory Tod4 SpinClifford Recovery
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem rest_mass_actual_inner_atlas_volume_le_native_density_bound
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] [SecondCountableTopology Y]
    (A : ActualSpatialMetricAtlas Y) (p : Y) (S : Set Y) (Sm : MeasurableSet S)
    (Ss : S⊆(A.chart p).source) (I : Set SpaceModel)
    (Im : MeasurableSet ((A.chart p) '' S)) (incl : (A.chart p) '' S⊆I)
    (d : ℝ) (cap : ∀ y∈((A.chart p) '' S),actualHorizontalChartDensity (A.metric p) y≤d) :
    A.volume S≤ENNReal.ofReal d*(volume : Measure SpaceModel) I := by
  let e := A.chart p
  let ρ := actualHorizontalChartDensity (A.metric p)
  let V : Measure SpaceModel := volume
  have R : A.volume S=A.chartVolume p S := by
    have H := congrArg (fun μ : Measure Y=>μ S) (A.volume_read p)
    rwa [Measure.restrict_apply Sm,Measure.restrict_apply Sm,inter_eq_self_of_subset_left Ss] at H
  have J : A.chartVolume p S=(V.withDensity (fun y=>ENNReal.ofReal (ρ y))) (e '' S) := by
    unfold ActualSpatialMetricAtlas.chartVolume
    rw [nullAreaWrittenChartMeasure_apply e p V ρ Sm,inter_eq_self_of_subset_left Ss]
  have Z : ∀ᵐ y ∂V.restrict (e '' S),ENNReal.ofReal (ρ y)≤ENNReal.ofReal d :=
    (ae_restrict_mem Im).mono (fun y hy=>ENNReal.ofReal_le_ofReal (cap y hy))
  have T := lintegral_mono_ae Z
  rw [lintegral_const,Measure.restrict_apply_univ] at T
  rw [R,J,withDensity_apply _ Im]
  apply T.trans
  gcongr

theorem rest_mass_actual_inner_product_slab_volume
    (a b : ℝ) (B : Set (ℝ×ℝ)) (Bm : MeasurableSet B) :
    (volume : Measure SpaceModel) (restMassInnerAxialProductEquiv ⁻¹' (Icc a b×ˢB))=
      ENNReal.ofReal (b-a)*
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) B := by
  have D := rest_mass_actual_inner_axial_product_volume
  have Z := congrArg (fun μ : Measure (ℝ×(ℝ×ℝ))=>μ (Icc a b×ˢB)) D.map_eq
  rw [Measure.map_apply D.measurable (measurableSet_Icc.prod Bm),Measure.prod_prod,Real.volume_Icc] at Z
  exact Z

theorem rest_mass_actual_inner_collar_volume_le_slabs
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] [SecondCountableTopology Y]
    (A : ActualSpatialMetricAtlas Y) (p : Y) (S : Set Y) (Sm : MeasurableSet S)
    (Ss : S⊆(A.chart p).source) (Im : MeasurableSet ((A.chart p) '' S))
    (a b : ℝ) (B : Set (ℝ×ℝ)) (Bm : MeasurableSet B)
    (read : (A.chart p) '' S⊆restMassInnerAxialProductEquiv ⁻¹' (Icc a b×ˢB))
    (d : ℝ) (cap : ∀ y∈((A.chart p) '' S),actualHorizontalChartDensity (A.metric p) y≤d) :
    A.volume S≤ENNReal.ofReal d*ENNReal.ofReal (b-a)*
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) B := by
  have H := rest_mass_actual_inner_atlas_volume_le_native_density_bound A p S Sm Ss _ Im read d cap
  rw [rest_mass_actual_inner_product_slab_volume a b B Bm,←mul_assoc] at H
  exact H

#print axioms rest_mass_actual_inner_atlas_volume_le_native_density_bound
#print axioms rest_mass_actual_inner_product_slab_volume
#print axioms rest_mass_actual_inner_collar_volume_le_slabs
end
end EMClassification.Tod3.RestHarmonic
