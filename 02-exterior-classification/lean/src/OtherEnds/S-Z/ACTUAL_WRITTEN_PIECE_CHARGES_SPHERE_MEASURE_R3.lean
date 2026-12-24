import TOD6_OTHER_END_ACTUAL_ORIGINAL_SPHERE_AREA_WRITTEN_RECEIPT_R2
import TOD6_OTHER_END_ACTUAL_MEASURABLE_PROJECTED_AREA_ATLAS_R3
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

theorem other_end_physical_written_label_piece_pays_actual_sphere_measure
    (H : ClassificationInput (M:=M) (S:=S)) {R : ℝ} (hs : H.GoodSphere R)
    (ν : Measure ActualEndUnitSphere)
    (hν : ∀ a : ActualEndUnitSphere, ν.restrict (extChartAt LabelPlaneModel a).source =
      (H.actualSphereLocalArea R a).restrict (extChartAt LabelPlaneModel a).source)
    (a : ActualEndUnitSphere) (t : ℝ) (J : Set ActualEndUnitSphere)
    (hJ : MeasurableSet J) (hSub : J ⊆ (extChartAt LabelPlaneModel a).source)
    (F : ActualEndUnitSphere → LabelPlane) (f : LabelPlane → LabelPlane)
    (hF : ∀ b ∈ J, F b = f (extChartAt LabelPlaneModel a b))
    (D : LabelPlane → LabelPlane →L[ℝ] LabelPlane)
    (hD : ∀ z ∈ (extChartAt LabelPlaneModel a) '' J,
      HasFDerivWithinAt f (D z) ((extChartAt LabelPlaneModel a) '' J) z)
    (C : ℝ) (hC : 0 ≤ C)
    (hPrice : ∀ z ∈ (extChartAt LabelPlaneModel a) '' J,
      |(D z).det| ≤ C * H.raySphereDensity (R:=R) a t z) :
    volume (F '' J) ≤ ENNReal.ofReal C * ν J := by
  let e : OpenPartialHomeomorph ActualEndUnitSphere LabelPlane := nullAreaRealExtOpenChart a
  have hh : J ⊆ e.source := hSub
  have hImage : e '' J = e.target ∩ nullAreaChartExtension e a ⁻¹' J := by
    ext z
    constructor
    · rintro ⟨b,hb,rfl⟩
      have hz := e.map_source (hh hb)
      refine ⟨hz,?_⟩
      change nullAreaChartExtension e a (e b) ∈ J
      rw [show nullAreaChartExtension e a (e b) = b by
        simp [nullAreaChartExtension,hz,e.left_inv (hh hb)]]
      exact hb
    · rintro ⟨hz,hzJ⟩
      refine ⟨e.symm z,?_,e.right_inv hz⟩
      simpa [nullAreaChartExtension,hz] using hzJ
  have hm : MeasurableSet (e '' J) := by
    rw [hImage]
    exact e.open_target.measurableSet.inter (hJ.preimage (nullAreaChartExtension_measurable e a))
  have he : F '' J = f '' (e '' J) := by
    ext y
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨e b,⟨b,hb,rfl⟩,(hF b hb).symm⟩
    · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
      exact ⟨b,hb,hF b hb⟩
  rw [he,H.other_end_actual_sphere_measure_reads_same_stationary_label_density hs ν hν a t J hJ hSub]
  refine (other_end_measurable_hit_piece_projected_area_le_physical_density
    volume (e '' J) hm f D hD _ C hPrice).trans ?_
  simp only [ENNReal.ofReal_mul hC]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_physical_written_label_piece_pays_actual_sphere_measure

