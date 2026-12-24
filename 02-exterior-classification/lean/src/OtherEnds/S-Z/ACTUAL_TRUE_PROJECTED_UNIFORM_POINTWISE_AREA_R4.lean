import TOD6_OTHER_END_ACTUAL_BILINEAR_PULLBACK_R2
import TOD6_OTHER_END_ACTUAL_TRUE_COLUMNS_CARTESIAN_DET_R3
import TOD6_OTHER_END_ACTUAL_FIXED_CHART_CANONICAL_BEAM_GRAM
import TOD6_OTHER_END_ACTUAL_PROJECTED_JACOBIAN_PAYS_ORIGINAL_SPHERE_R3
import TOD6_OTHER_END_ACTUAL_ARBITRARY_END_STRICT_AF_METRIC_R7
import TOD6_OTHER_END_ACTUAL_FAR_END_SAME_CUT_TUBE_R9
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨finrank_euclideanSpace_fin⟩
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput.ActualSphereRay
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
  {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x₀ hR}
  {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}
attribute [local instance] actualPathCoverTopology

/-- Pointwise area price in an arbitrary fixed true spacetime chart on
the original end, for an actual geodesic to the original sphere. -/
theorem other_end_true_projected_hit_uniform_pointwise_area_price
    (A : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (proj : SpaceModel →L[ℝ] LabelPlane) (hProj : ∀ v, ‖proj v‖ ≤ ‖v‖) :
    ∃ R₁ ≥ max A.R₀ 1,
      ∀ {x₀ : H.outside} {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x₀ hR}
        {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M},
        E.Shot E.start s k f → H.GoodSphere R →
        ∀ (a : ActualEndUnitSphere) (z : LabelPlane)
      (_hz : z ∈ (extChartAt LabelPlaneModel a).target)
      (_ha : (extChartAt LabelPlaneModel a).symm z = E.final)
      (q : M) (P : ℝ × LabelPlane → SpaceTimeModel) (τ : LabelPlane → ℝ)
      (X : LabelPlane → SpaceModel), τ z = s → R₁ < ‖X z‖ →
      A.ι (X z) ∈ (extChartAt STModel q).source →
      (∀ᶠ b in 𝓝 (s,z), P b ∈ (extChartAt STModel q).target ∧
        H.sphereRayEndpoint R E.time (b.1,(extChartAt LabelPlaneModel a).symm b.2) =
          (extChartAt STModel q).symm (P b)) →
      (∀ᶠ y in 𝓝 z, P (τ y,y) = extChartAt STModel q (A.ι (X y))) →
      DifferentiableAt ℝ P (s,z) → DifferentiableAt ℝ τ z → DifferentiableAt ℝ X z →
      |(fderiv ℝ (proj ∘ X) z).det| ≤ 2 * H.raySphereDensity (R:=R) a E.time z := by
  obtain ⟨R₁,hR₁,hLow⟩ := H.other_end_actual_uniform_written_metric_comparison A
  refine ⟨R₁,hR₁,?_⟩
  intro x₀ R hR E s k f h hs a z hz ha q P τ X hτ hFar hSrc hP hWrite hPD hτD hXD
  let J := (extChartAt STModel q) ∘ A.ι
  have hJ0 : ContDiffAt ℝ ∞ J (X z) := H.other_end_actual_written_initial_end_smooth_at
    A q (X z) ((le_max_left _ _).trans_lt (hR₁.trans_lt hFar)) hSrc
  have hJ := hJ0.differentiableAt (by simp)
  have hZ := hWrite.self_of_nhds
  change P (τ z,z) = extChartAt STModel q (A.ι (X z)) at hZ
  rw [hτ] at hZ
  let B := chartB (coordTensor H.g q) (P (s,z))
  let Gcut := otherEndWrittenBilinearPullback B (fderiv ℝ J (X z))
  have hSym (u v : SpaceTimeModel) : B u v = B v u :=
    chartB_symm H.g H.lorentz q (P (s,z)) u v
  have hhSym (u v : SpaceModel) : Gcut u v = Gcut v u := hSym _ _
  have hLow' (u : SpaceModel) : ‖u‖^2/2 ≤ Gcut u u := by
    change _ ≤ chartB (coordTensor H.g q) (P (s,z))
      (fderiv ℝ J (X z) u) (fderiv ℝ J (X z) u)
    rw [hZ]
    exact hLow (X z) hFar q hSrc u
  have hCols := h.other_end_any_original_beam_chart_reads_canonical_label_gram hs a z hz ha q P hP
  have hh := other_end_same_beam_columns_give_the_original_Cartesian_screen
    (E:=E) a z P τ J X hτ hPD hτD hJ hXD hWrite (otherEndWrittenBilinearPullback B (ContinuousLinearMap.id ℝ SpaceTimeModel)) hSym Gcut
    (fun _ _ => rfl) hCols
  exact h.other_end_actual_projected_jacobian_pays_twice_original_sphere_density hs a z hz
    (congrArg Subtype.val ha) Gcut hhSym hLow' proj hProj X hXD hh

end ClassificationInput.ActualSphereRay
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualSphereRay.other_end_true_projected_hit_uniform_pointwise_area_price

