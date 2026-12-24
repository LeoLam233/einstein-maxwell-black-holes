import NULL_AREA_RAY_REGION_EVENTUALLY_OPEN

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- The exact physical TT limit of §2 pays the uniform margin
used for the open true horizon testing region, without replacing
it by the weaker pointwise timelikeness statement. -/
theorem rayRegion_open_eventually_of_physical_norm_limit
    (a : ℝ) (ha : a < 0)
    (hLim : Tendsto (fun X : SpaceModel =>
      H.g (H.selectedEnd.ι X) (H.T (H.selectedEnd.ι X)) (H.T (H.selectedEnd.ι X)))
      (Filter.comap (fun X : SpaceModel => ‖X‖) atTop) (𝓝 a)) :
    ∀ᶠ R : ℝ in atTop, H.GoodSphere R ∧ IsOpen (H.rayRegion R) := by
  apply H.goodSphere_and_rayRegion_open_eventually_of_initial_margin
  let δ := -a/2
  have hδ : 0 < δ := by dsimp [δ]; linarith only [ha]
  have hlt : a < -δ := by dsimp [δ]; linarith only [ha]
  have he := hLim.eventually (Iio_mem_nhds hlt)
  change {x : SpaceModel | H.g (H.selectedEnd.ι x) (H.T (H.selectedEnd.ι x))
    (H.T (H.selectedEnd.ι x)) < -δ} ∈ Filter.comap (fun x : SpaceModel => ‖x‖) atTop at he
  obtain ⟨Q,hQ,hQS⟩ := Filter.mem_comap.mp he
  obtain ⟨R,hR⟩ := eventually_atTop.1 hQ
  refine ⟨δ,hδ,R,?_⟩
  intro X hX
  exact (show H.g (H.selectedEnd.ι X) (H.T (H.selectedEnd.ι X))
    (H.T (H.selectedEnd.ι X)) < -δ from hQS (hR _ hX)).le

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.rayRegion_open_eventually_of_physical_norm_limit
