import NULL_AREA_ACTUAL_SPHERE_MEASURE
import NULL_AREA_CHART_SET_INTEGRAL_R2

open Set Filter Function MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S)) {R : ℝ}

/-- The actual finite sphere area, identified in every chart and at
every stationary time by the physical induced metric. -/
def actualSphereArea (hs : H.GoodSphere R) (a₀ : ActualEndUnitSphere) : Measure ActualEndUnitSphere :=
  Classical.choose (H.actualSphereArea_exists hs a₀)

theorem actualSphereArea_finite (hs : H.GoodSphere R) (a₀ : ActualEndUnitSphere) :
    IsFiniteMeasure (H.actualSphereArea hs a₀) :=
  (Classical.choose_spec (H.actualSphereArea_exists hs a₀)).1

theorem actualSphereArea_read (hs : H.GoodSphere R) (a₀ a : ActualEndUnitSphere) :
    (H.actualSphereArea hs a₀).restrict (extChartAt LabelPlaneModel a).source =
      (H.actualSphereLocalArea R a).restrict (extChartAt LabelPlaneModel a).source :=
  (Classical.choose_spec (H.actualSphereArea_exists hs a₀)).2 a

/-- A signed integration against the original physical dA is exactly
integration against its genuine positive two-dimensional chart
density, read at the actual starting time of the same finite tube. -/
theorem actualSphereArea_chart_integral (hs : H.GoodSphere R) (a₀ a : ActualEndUnitSphere)
    (t : ℝ) {A : Set ActualEndUnitSphere} (hA : MeasurableSet A)
    (hsub : A ⊆ (extChartAt LabelPlaneModel a).source)
    (w : ActualEndUnitSphere → ℝ) (hw : Measurable w) :
    (∫ y in A, w y ∂H.actualSphereArea hs a₀) =
      ∫ z in (extChartAt LabelPlaneModel a) '' A,
        H.raySphereDensity (R:=R) a t z * w ((extChartAt LabelPlaneModel a).symm z) := by
  let e : OpenPartialHomeomorph ActualEndUnitSphere LabelPlane := nullAreaRealExtOpenChart a
  let ρ := H.raySphereDensity (R:=R) a 0
  have hRes : (H.actualSphereArea hs a₀).restrict A = (H.actualSphereLocalArea R a).restrict A := by
    have hr := congrArg (fun ν : Measure ActualEndUnitSphere => ν.restrict A) (H.actualSphereArea_read hs a₀ a)
    rwa [Measure.restrict_restrict hA,Measure.restrict_restrict hA,inter_eq_self_of_subset_left hsub] at hr
  have hI : MeasurableSet (e '' A) := nullArea_regular_image_borel e hA hsub
  have hT : e '' A ⊆ e.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (hsub hx)
  have hcont : ContinuousOn ρ (e '' A) :=
    fun z hz => (H.raySphereDensity_continuousAt hs.far a 0 (hT hz)).continuousWithinAt
  have hm : AEMeasurable ρ (volume.restrict (e '' A)) := hcont.aemeasurable hI
  have hEq : ρ = H.raySphereDensity (R:=R) a t :=
    funext fun z => H.raySphereDensity_stationary a hs.far 0 t z
  change (∫ y, w y ∂(H.actualSphereArea hs a₀).restrict A) = _
  rw [hRes,← hEq]
  exact nullArea_written_chart_setIntegral e a volume ρ hA hsub w hw hm
    (fun _ _ => Real.sqrt_nonneg _)

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualSphereArea_finite
#print axioms EMClassification.ClassificationInput.actualSphereArea_read
#print axioms EMClassification.ClassificationInput.actualSphereArea_chart_integral
