import NULL_AREA_ACTUAL_SPHERE_INTEGRAL
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff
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

/-- The true induced density on every label cell contributes
precisely its share of the original spherical area, and is
integrable there because the cell is in its compact chart core. -/
theorem actualSphereArea_chartCell_density (hs : H.GoodSphere R)
    (a₀ a : ActualEndUnitSphere) (t : ℝ) {C K : Set ActualEndUnitSphere}
    (hC : MeasurableSet C) (hK : IsCompact K)
    (hCK : C ⊆ K) (hKS : K ⊆ (extChartAt LabelPlaneModel a).source) :
    let e := extChartAt LabelPlaneModel a
    let ρ := H.raySphereDensity (R:=R) a t
    IntegrableOn ρ (e '' C) ∧
      (∫ z in e '' C, ρ z) = (H.actualSphereArea hs a₀ C).toReal := by
  let e := extChartAt LabelPlaneModel a
  let ρ := H.raySphereDensity (R:=R) a t
  have hKT : e '' K ⊆ e.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_source (hKS hx)
  have hK' : IsCompact (e '' K) := hK.image_of_continuousOn ((continuousOn_extChartAt a).mono hKS)
  have hρ : ContinuousOn ρ (e '' K) := fun z hz =>
    (H.raySphereDensity_continuousAt hs.far a t (hKT hz)).continuousWithinAt
  have hI : IntegrableOn ρ (e '' K) (volume : Measure LabelPlane) :=
    hρ.integrableOn_compact hK'
  refine ⟨hI.mono_set (image_mono hCK),?_⟩
  have hh := H.actualSphereArea_chart_integral hs a₀ a t hC (hCK.trans hKS)
    (fun _ => (1:ℝ)) measurable_const
  change (∫ x in C, (1:ℝ) ∂H.actualSphereArea hs a₀) =
    ∫ z in e '' C, ρ z * 1 at hh
  rw [integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply_univ] at hh
  simpa only [mul_one] using hh.symm

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualSphereArea_chartCell_density
