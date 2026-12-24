import integration_tod3.PairedFluxActualPhysicalSeam
import integration_tod3.SpinActualSpaceCubeVolume

/-! The true compact reflected seam has zero *same physical* volume.
Two genuine half-box Stokes books can therefore be glued without
subtracting a wall-volume term, even when the switched divergence
is only defined separately on each open half. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinClifford
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000

theorem actual_native_cartesian_collar_plane_has_zero_volume (s : ℝ) :
    (volume : Measure SpaceModel) (actualSpaceCubeEquiv ⁻¹' (univ×ˢ ({s}:Set ℝ)))=0 := by
  let P : Set CubePoint := univ×ˢ ({s}:Set ℝ)
  have Pm : MeasurableSet P := MeasurableSet.univ.prod (measurableSet_singleton _)
  have M := actual_spaceCubeEquiv_preserves_volume
  rw [←Measure.map_apply M.measurable Pm,M.map_eq]
  change ((volume : Measure (ℝ×ℝ)).prod (volume : Measure ℝ)) (univ×ˢ ({s}:Set ℝ))=0
  rw [Measure.prod_prod,measure_singleton,mul_zero]

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M]

theorem actual_native_physical_compact_collar_seam_null
    (A : ActualSpatialMetricAtlas M) (p : M) (U : Set M) (Um : MeasurableSet U)
    (inside : U⊆(A.chart p).source) (s : ℝ)
    (h : (A.chart p) '' U⊆actualSpaceCubeEquiv ⁻¹' (univ×ˢ ({s}:Set ℝ))) :
    A.volume U=0 := by
  let e := A.chart p
  let ρ := actualHorizontalChartDensity (A.metric p)
  have W := congrArg (fun μ : Measure M=>μ U) (A.volume_read p)
  rw [Measure.restrict_apply Um,Measure.restrict_apply Um,inter_eq_self_of_subset_left inside] at W
  have V : (volume : Measure SpaceModel) (e '' U)=0 := measure_mono_null h
    (actual_native_cartesian_collar_plane_has_zero_volume s)
  change A.volume U=A.chartVolume p U at W
  rw [W,ActualSpatialMetricAtlas.chartVolume,
    nullAreaWrittenChartMeasure_apply e p volume ρ Um,inter_eq_self_of_subset_left inside]
  exact withDensity_absolutelyContinuous _ _ V

omit [BorelSpace M] [Nonempty M] [SecondCountableTopology M] in
theorem ActualNativeSwitchedCollar.face_zero_from_actual_normal_zero
    {A : ActualSpatialMetricAtlas M} (C : ActualNativeSwitchedCollar A) (s : ℝ)
    (f : ∀ q,actualNativeSpinCollarFace (A.metric C.p) C.field s q=0) :
    C.face s=0 := by
  unfold ActualNativeSwitchedCollar.face
  simp only [f,mul_zero,integral_zero]

theorem actual_native_switched_two_half_boxes_global_test_zero
    (A : ActualSpatialMetricAtlas M) (p : M) (L R : ActualNativeSwitchedCollar A)
    (s : ℝ) (w : M→ℝ) (wm : Measurable w)
    (inside : L.U∩R.U⊆(A.chart p).source)
    (seam : (A.chart p) '' (L.U∩R.U)⊆actualSpaceCubeEquiv ⁻¹' (univ×ˢ ({s}:Set ℝ)))
    (LI : IntegrableOn w L.U A.volume) (RI : IntegrableOn w R.U A.volume)
    (lread : ∀ x∈L.U,w x=L.chartIntegrand (A.chart L.p x))
    (rread : ∀ x∈R.U,w x=R.chartIntegrand (A.chart R.p x))
    (outerL : L.face L.near=0) (outerR : R.face R.far=0)
    (wallL : ∀ q,actualNativeSpinCollarFace (A.metric L.p) L.field L.far q=0)
    (wallR : ∀ q,actualNativeSpinCollarFace (A.metric R.p) R.field R.near q=0) :
    (∫ x in L.U∪R.U,w x ∂A.volume)=0 := by
  have aeD : AEDisjoint A.volume L.U R.U :=
    actual_native_physical_compact_collar_seam_null A p (L.U∩R.U) (L.meas.inter R.meas) inside s seam
  rw [setIntegral_union₀ aeD R.meas.nullMeasurableSet LI RI,
    L.actual_Stokes_in_common_volume w wm lread,R.actual_Stokes_in_common_volume w wm rread,
    L.face_zero_from_actual_normal_zero L.far wallL,R.face_zero_from_actual_normal_zero R.near wallR,
    outerL,outerR,sub_self,add_zero]

#print axioms actual_native_cartesian_collar_plane_has_zero_volume
#print axioms actual_native_physical_compact_collar_seam_null
#print axioms ActualNativeSwitchedCollar.face_zero_from_actual_normal_zero
#print axioms actual_native_switched_two_half_boxes_global_test_zero
end
end EMClassification.Tod3.SwitchedFlux