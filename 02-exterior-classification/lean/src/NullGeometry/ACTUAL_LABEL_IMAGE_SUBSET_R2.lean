import TOD6_ACTUAL_OPEN_CELL_GEOMETRY_R2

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
  [MeasurableSpace M] [BorelSpace M]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Every actual open-ray chart cell projects inside the very same
physical base carrying the compact tested graph, including when the
parameter is critical. -/
theorem actualGraphBox_labelImage_subset {x₀ : H.outside} {R : ℝ} {hR : H.R < R} {t : ℝ}
    (hs : H.GoodSphere R) (a : ActualEndUnitSphere) {C : Set ActualEndUnitSphere}
    (hC : MeasurableSet C) (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    {A : Set (ℝ × SpaceModel)} {W : Set M} (hW : MeasurableSet W) {b : SpaceModel → ℝ}
    (hBox : let e := extChartAt STModel p
      let J := fluxBoxFrame 1 (by norm_num)
      let Φ := fun q : ℝ × SpaceModel => e.symm (z₀+L (J q))
      W ⊆ Φ '' A ∧
      (∀ q ∈ A, z₀+L (J q) ∈ e.target) ∧
      (∀ q ∈ A, Φ q ∈ frontier (H.spherePast hR t) ↔ q.1 = b q.2) ∧
      (∀ q ∈ A, FutureTimelike H.g H.timeDirection (Φ q)
        (chartBackward p (Φ q) (L (eAxis 0))))) :
    let J := fluxBoxFrame 1 (by norm_num)
    let Φ := fun q : ℝ × SpaceModel => (extChartAt STModel p).symm (z₀+L (J q))
    let F := nullAreaGraphProjection ∘ H.actualBeamBoxWrite R t a p z₀ L
    let D := H.actualBeamBox_openCell (x₀:=x₀) hR t a C W
    F '' D ⊆ {y | (b y,y) ∈ A ∧ Φ (b y,y) ∈ W} := by
  let J := fluxBoxFrame 1 (by norm_num)
  let Φ := fun q : ℝ × SpaceModel => (extChartAt STModel p).symm (z₀+L (J q))
  let P := H.actualBeamBoxWrite R t a p z₀ L
  let F := nullAreaGraphProjection ∘ P
  let D := H.actualBeamBox_openCell (x₀:=x₀) hR t a C W
  change F '' D ⊆ _
  rintro _ ⟨c,hc,rfl⟩
  have hw := hc.2.2.1
  obtain ⟨g,hg,he⟩ := hBox.1 hw
  have hp := H.actualBeamBox_hit_coords R t a p z₀ L c g.1 g.2 he.symm (hBox.2.1 g hg)
  have hF : F c = g.2 := hp.2.2
  have h0 : P c 0 = g.1 := hp.2.1
  have hGeo := (H.actualBeamBox_openCell_geometry (x₀:=x₀) hs a p z₀ L hC hW hBox).2.2.2 c hc
  have hb : b (F c) = P c 0 := hGeo.2.2.2.1
  change (b (F c),F c) ∈ A ∧ Φ (b (F c),F c) ∈ W
  rw [hb,hF,h0,Prod.mk.eta]
  have hm : Φ g ∈ W := by
    change Φ g = _ at he
    rw [he]
    exact hw
  exact ⟨hg,hm⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualGraphBox_labelImage_subset
