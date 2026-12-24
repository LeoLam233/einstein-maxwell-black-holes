import TOD6_ACTUAL_OPEN_CELL_GEOMETRY_R2
import TOD6_ACTUAL_LABEL_IMAGE_DISJOINT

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

/-- Distinct true sphere cells cannot duplicate the actual graph
area even though they use different smooth affine parameter maps. -/
theorem actualGraphBox_label_affine_images_disjoint {ι : Type*} {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t : ℝ} (hs : H.GoodSphere R)
    (a : ι → ActualEndUnitSphere) (C : ι → Set ActualEndUnitSphere)
    (hC : Pairwise (Disjoint on C)) (hmC : ∀ i, MeasurableSet (C i))
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    {A : Set (ℝ × SpaceModel)} {W : Set M} (hW : MeasurableSet W)
    {b : SpaceModel → ℝ}
    (hBox : let e := extChartAt STModel p
      let J := fluxBoxFrame 1 (by norm_num)
      let Φ := fun q : ℝ × SpaceModel => e.symm (z₀+L (J q))
      W ⊆ Φ '' A ∧
      (∀ q ∈ A, z₀+L (J q) ∈ e.target) ∧
      (∀ q ∈ A, Φ q ∈ frontier (H.spherePast hR t) ↔ q.1 = b q.2) ∧
      (∀ q ∈ A, FutureTimelike H.g H.timeDirection (Φ q)
        (chartBackward p (Φ q) (L (eAxis 0))))) :
    let F := fun i => nullAreaGraphProjection ∘ H.actualBeamBoxWrite R t (a i) p z₀ L
    let D := fun i => H.actualBeamBox_openCell (x₀:=x₀) hR t (a i) (C i) W
    Pairwise (Disjoint on fun i => F i '' D i) := by
  let Φ := fun q : ℝ × SpaceModel => (extChartAt STModel p).symm
    (z₀+L (fluxBoxFrame 1 (by norm_num) q))
  let ec := fun i => extChartAt LabelPlaneModel (a i)
  let P := fun i => H.actualBeamBoxWrite R t (a i) p z₀ L
  let F := fun i => nullAreaGraphProjection ∘ P i
  let D := fun i => H.actualBeamBox_openCell (x₀:=x₀) hR t (a i) (C i) W
  let param := fun i c =>
    ((rayParameterFrame.symm c).1,(ec i).symm (rayParameterFrame.symm c).2)
  have hGeo (i : ι) := (H.actualBeamBox_openCell_geometry (x₀:=x₀) hs
    (a i) p z₀ L (hmC i) hW hBox).2.2.2
  have hRead (i : ι) (c : SpaceModel) (hc : c ∈ D i) :
      H.sphereRayEndpoint R t (param i c) = Φ (b (F i c),F i c) := by
    obtain ⟨q,hq,heq⟩ := hBox.1 hc.2.2.1
    have ht := H.actualBeamBox_hit_coords R t (a i) p z₀ L c q.1 q.2 heq.symm (hBox.2.1 q hq)
    have hb := (hGeo i c hc).2.2.2.1
    change b (F i c) = P i c 0 at hb
    have hF : F i c = q.2 := ht.2.2
    have hu : P i c 0 = q.1 := ht.2.1
    rw [hb,hF,hu]
    exact heq.symm
  change Pairwise (Disjoint on fun i => F i '' D i)
  intro i j hij
  apply disjoint_left.mpr
  rintro y ⟨c,hc,rfl⟩ ⟨d,hd,he⟩
  have heq : H.sphereRayEndpoint R t (param i c) = H.sphereRayEndpoint R t (param j d) := by
    rw [hRead i c hc,hRead j d hd,he]
  have hc' : param i c ∈ H.openRayParameters x₀ hR t := hc.2.1
  have hd' : param j d ∈ H.openRayParameters x₀ hR t := hd.2.1
  have hp := sphereRayEndpoint_injOn_open hs hc' hd' heq
  have hyi : (param i c).2 ∈ C i := hc.2.2.2
  have hyj : (param i c).2 ∈ C j := hp.symm ▸ (show (param j d).2 ∈ C j from hd.2.2.2)
  exact Set.disjoint_left.mp (hC hij) hyi hyj

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualGraphBox_label_affine_images_disjoint
