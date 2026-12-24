import TOD2_REALIZATION_KN_ACTUAL_SIX_SPHERE_CHARTS_SMOOTH_TRANSITIONS_R2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! The smooth structure actually used by the global Kerr–Newman realization.
Its charts are the signed cyclic square-root charts already used to write g and F. -/
namespace EMClassification.KNConverse
open Set
open scoped Manifold ContDiff
noncomputable section
set_option autoImplicit false

abbrev KNActualSphereModel := modelWithCornersSelf ℝ (ℝ×ℝ)

theorem knOriginalUnitSphereIsManifold :
    letI : ChartedSpace (ℝ×ℝ) KNUnitDirection := knOriginalUnitSphereChartedSpace
    IsManifold KNActualSphereModel ((⊤ : ENat) : WithTop ENat) KNUnitDirection := by
  let _ : ChartedSpace (ℝ×ℝ) KNUnitDirection := knOriginalUnitSphereChartedSpace
  apply isManifold_of_contDiffOn KNActualSphereModel ∞ KNUnitDirection
  intro e e' he he'
  change e ∈ range (fun p : Fin 3×Bool => knActualSphereHemisphereChart p.1 p.2) at he
  change e' ∈ range (fun p : Fin 3×Bool => knActualSphereHemisphereChart p.1 p.2) at he'
  rcases he with ⟨⟨i,b⟩,rfl⟩
  rcases he' with ⟨⟨j,c⟩,rfl⟩
  let C := knActualSphereHemisphereChart i b
  let D := knActualSphereHemisphereChart j c
  have S : (C.symm.trans D).source ⊆ originalPoleDisk := by
    rw [OpenPartialHomeomorph.trans_source]
    intro z hz
    change z∈C.target ∩ C.symm ⁻¹' D.source at hz
    have hZ := hz.1
    change z∈(knActualSphereHemisphereChart i b).target at hZ
    rwa [kn_actual_hemisphere_rotation_target_eq] at hZ
  have h := (kn_actual_sphere_component_transition_smooth i j b c).mono S
  simpa [KNActualSphereModel,C,D,Function.comp_def] using h

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.knOriginalUnitSphereIsManifold
