import NULL_AREA_ACTUAL_SPHERE_MEASURE
open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput

theorem other_end_actual_sphere_measure_reads_same_stationary_label_density
    (H : ClassificationInput (M:=M) (S:=S)) {R : ℝ} (hs : H.GoodSphere R)
    (ν : Measure ActualEndUnitSphere)
    (hν : ∀ a : ActualEndUnitSphere, ν.restrict (extChartAt LabelPlaneModel a).source =
      (H.actualSphereLocalArea R a).restrict (extChartAt LabelPlaneModel a).source)
    (a : ActualEndUnitSphere) (t : ℝ) (J : Set ActualEndUnitSphere)
    (hJ : MeasurableSet J) (hSub : J ⊆ (extChartAt LabelPlaneModel a).source) :
    ν J = ∫⁻ z in (extChartAt LabelPlaneModel a) '' J,
      ENNReal.ofReal (H.raySphereDensity (R:=R) a t z) ∂volume := by
  let e : OpenPartialHomeomorph ActualEndUnitSphere LabelPlane := nullAreaRealExtOpenChart a
  have hSub' : J ⊆ e.source := hSub
  have hE : e '' J = e.target ∩ nullAreaChartExtension e a ⁻¹' J := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hz := e.map_source (hSub' hq)
      refine ⟨hz,?_⟩
      change nullAreaChartExtension e a (e q) ∈ J
      rw [show nullAreaChartExtension e a (e q) = q by
        simp [nullAreaChartExtension,hz,e.left_inv (hSub' hq)]]
      exact hq
    · rintro ⟨hz,hJz⟩
      refine ⟨e.symm z,?_,e.right_inv hz⟩
      simpa [nullAreaChartExtension,hz] using hJz
  have hMeas : MeasurableSet (e '' J) := by
    rw [hE]
    exact e.open_target.measurableSet.inter (hJ.preimage (nullAreaChartExtension_measurable e a))
  have hEq := congrArg (fun μ : Measure ActualEndUnitSphere => μ J) (hν a)
  rw [Measure.restrict_apply hJ,Measure.restrict_apply hJ,inter_eq_self_of_subset_left hSub] at hEq
  change ν J = ∫⁻ z in e '' J, ENNReal.ofReal (H.raySphereDensity (R:=R) a t z) ∂volume
  rw [hEq,actualSphereLocalArea,nullAreaWrittenChartMeasure_apply e a volume _ hJ,
    inter_eq_self_of_subset_left hSub',withDensity_apply _ hMeas]
  apply lintegral_congr_ae
  refine Eventually.of_forall ?_
  intro z
  exact congrArg ENNReal.ofReal (H.raySphereDensity_stationary a hs.far 0 t z)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_sphere_measure_reads_same_stationary_label_density