import TOD6_OTHER_END_ACTUAL_TRUE_PROJECTED_UNIFORM_POINTWISE_AREA_R4
import TOD6_OTHER_END_ACTUAL_C2_OPEN_WINDOWS
import TOD6_OTHER_END_ACTUAL_GLOBAL_LABEL_TARGET_HIT_R2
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
variable {H : ClassificationInput (M:=M) (S:=S)} {x₀ : H.outside}
attribute [local instance] actualPathCoverTopology

/-- Uniform far cutoff for all actual pointwise prices. At a neighboring
admitted label the proof uses its own shot, but the same C² writing
of the complete family. This supplies exactly the derivative required
by the area formula on one measured piece. -/
theorem other_end_actual_pointwise_price_in_a_fixed_moving_hit_chart
    (A : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (proj : SpaceModel →L[ℝ] LabelPlane) (hProj : ∀ v, ‖proj v‖ ≤ ‖v‖) :
    ∃ R₁ ≥ max A.R₀ 1, ∀ {R : ℝ} (hR : H.R < R) (_hs : H.GoodSphere R)
      (t : ℝ) (a : ActualEndUnitSphere) (z : LabelPlane)
      (p : M) (P : ℝ × LabelPlane → SpaceTimeModel) (τ : LabelPlane → ℝ)
      (X : LabelPlane → SpaceModel),
      z ∈ (extChartAt LabelPlaneModel a).target →
      R₁ < ‖X z‖ → A.ι (X z) ∈ (extChartAt STModel p).source →
      ContDiffAt ℝ (1+1) P (τ z,z) → ContDiffAt ℝ (1+1) τ z →
      ContDiffAt ℝ (1+1) X z →
      (∀ᶠ b in 𝓝 (τ z,z), P b ∈ (extChartAt STModel p).target ∧
        H.sphereRayEndpoint R t (b.1,(extChartAt LabelPlaneModel a).symm b.2) =
          (extChartAt STModel p).symm (P b)) →
      (∀ᶠ b in 𝓝 z, P (τ b,b) = extChartAt STModel p (A.ι (X b))) →
      ∀ᶠ y in 𝓝 z, H.admittedRay x₀ hR t ((extChartAt LabelPlaneModel a).symm y) (τ y) →
        |(fderiv ℝ (proj ∘ X) y).det| ≤ 2 * H.raySphereDensity (R:=R) a t y := by
  obtain ⟨R₁,hR₁,hPrice⟩ :=
    ActualSphereRay.other_end_true_projected_hit_uniform_pointwise_area_price A proj hProj
  refine ⟨R₁,hR₁,?_⟩
  intro R hR hs t a z p P τ X hz hFar hSrc hPC hτC hXC hBeam hWrite
  let j := extChartAt LabelPlaneModel a
  have hZ : ∀ᶠ y in 𝓝 z, y ∈ j.target := (isOpen_extChartAt_target a).eventually_mem hz
  have hRad := hXC.continuousAt.norm.eventually_mem (Ioi_mem_nhds hFar)
  have hAC : ContinuousAt A.ι (X z) :=
    A.smooth.continuousOn.continuousAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
      ((le_max_left _ _).trans_lt (hR₁.trans_lt hFar)))
  have hSn : ∀ᶠ y in 𝓝 z, A.ι (X y) ∈ (extChartAt STModel p).source :=
    (hAC.comp hXC.continuousAt).eventually_mem ((isOpen_extChartAt_source p).mem_nhds hSrc)
  let J := fun b : LabelPlane => (τ b,b)
  have hJ : Tendsto J (𝓝 z) (𝓝 (τ z,z)) :=
    hτC.continuousAt.tendsto.prodMk_nhds tendsto_id
  have hBn := hJ.eventually (eventually_eventually_nhds.2 hBeam)
  have hWn := eventually_eventually_nhds.2 hWrite
  have hPn := hJ.eventually (other_end_actual_C2_germ_has_eventually_differentiable_readback P (τ z,z) hPC)
  have hτn := other_end_actual_C2_germ_has_eventually_differentiable_readback τ z hτC
  have hXn := other_end_actual_C2_germ_has_eventually_differentiable_readback X z hXC
  filter_upwards [hZ,hRad,hSn,hBn,hWn,hPn,hτn,hXn] with y hy hr hp hb hw hd htd hxd
  rintro ⟨E,he,hea,k,f,h⟩
  have hE := hPrice h hs a y hy hea.symm p P τ X rfl hr hp
    (by simpa only [he] using hb) hw hd htd hxd
  rwa [he] at hE

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_pointwise_price_in_a_fixed_moving_hit_chart


