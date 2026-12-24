import TOD6_ACTUAL_ORIENTED_GRAPHBOX
import TOD6_ACTUAL_BEAM_ADMITTED_COORDS
import NULL_AREA_ACTUAL_OPEN_CELL
import NULL_AREA_ACTUAL_BEAM_BOX_INJECTIVE_R2
import NULL_AREA_ACTUAL_CRITICAL_IMAGE_NULL
import NULL_AREA_ACTUAL_TERMINAL_IMAGE_NULL_R4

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

/-- Geometry of the actual open parameter cell inside one oriented
past box. The true height, injectivity, and null exceptional image
are acquired simultaneously on the original parameter cell. -/
theorem actualBeamBox_openCell_geometry {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t : ℝ} (hs : H.GoodSphere R)
    (a : ActualEndUnitSphere) (p : M) (z₀ : SpaceTimeModel)
    (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel) {C : Set ActualEndUnitSphere} (hC : MeasurableSet C)
    {A : Set (ℝ × SpaceModel)} {b : SpaceModel → ℝ} {W : Set M}
    (hW : MeasurableSet W)
    (hBox : let e := extChartAt STModel p
      let J := fluxBoxFrame 1 (by norm_num)
      let Φ := fun q : ℝ × SpaceModel => e.symm (z₀+L (J q))
      W ⊆ Φ '' A ∧
      (∀ q ∈ A, z₀+L (J q) ∈ e.target) ∧
      (∀ q ∈ A, Φ q ∈ frontier (H.spherePast hR t) ↔ q.1 = b q.2) ∧
      (∀ q ∈ A, FutureTimelike H.g H.timeDirection (Φ q)
        (chartBackward p (Φ q) (L (eAxis 0))))) :
    let P := H.actualBeamBoxWrite R t a p z₀ L
    let F := nullAreaGraphProjection ∘ P
    let D := H.actualBeamBox_openCell (x₀:=x₀) hR t a C W
    let Ray := fun c : SpaceModel =>
      ((rayParameterFrame.symm c).1,(extChartAt LabelPlaneModel a).symm (rayParameterFrame.symm c).2)
    MeasurableSet D ∧ InjOn F D ∧ volume (F '' {c ∈ D | (fderiv ℝ F c).det = 0}) = 0 ∧
    ∀ c ∈ D, H.admittedRay x₀ hR t (Ray c).2 (Ray c).1 ∧
      H.sphereRayEndpoint R t (Ray c) ∈ (extChartAt STModel p).source ∧
      FutureTimelike H.g H.timeDirection (H.sphereRayEndpoint R t (Ray c))
        (chartBackward p (H.sphereRayEndpoint R t (Ray c)) (L (eAxis 0))) ∧
      b (F c) = P c 0 ∧ ContDiffAt ℝ (1+1) P c := by
  let e := extChartAt STModel p
  let J := fluxBoxFrame 1 (by norm_num)
  let Φ := fun q : ℝ × SpaceModel => e.symm (z₀+L (J q))
  let P := H.actualBeamBoxWrite R t a p z₀ L
  let F := nullAreaGraphProjection ∘ P
  let D := H.actualBeamBox_openCell (x₀:=x₀) hR t a C W
  let Ray := fun c : SpaceModel =>
    ((rayParameterFrame.symm c).1,(extChartAt LabelPlaneModel a).symm (rayParameterFrame.symm c).2)
  obtain ⟨hSub,hMap,hFr,hV⟩ := hBox
  have hChart : W ⊆ e.source := by
    intro y hy
    obtain ⟨q,hq,rfl⟩ := hSub hy
    exact e.map_target (hMap q hq)
  have hReads (c : SpaceModel) (hc : c ∈ D) :
      H.admittedRay x₀ hR t (Ray c).2 (Ray c).1 ∧
      FutureTimelike H.g H.timeDirection (H.sphereRayEndpoint R t (Ray c))
        (chartBackward p (H.sphereRayEndpoint R t (Ray c)) (L (eAxis 0))) ∧
      H.sphereRayEndpoint R t (Ray c) = Φ (P c 0,F c) ∧ b (F c) = P c 0 := by
    have had : H.admittedRay x₀ hR t (Ray c).2 (Ray c).1 :=
      physicalRayCut_open_admitted hs hc.2.1.1 hc.2.1.2
    obtain ⟨q,hq,hEq⟩ := hSub hc.2.2.1
    have hHit : H.sphereRayEndpoint R t (Ray c) = Φ q := hEq.symm
    have hcr := H.actualBeamBox_hit_coords R t a p z₀ L c q.1 q.2 hHit (hMap q hq)
    have hF : F c = q.2 := hcr.2.2
    have hQ : q.1 = b q.2 := (hFr q hq).mp (by
      change Φ q ∈ frontier (H.spherePast hR t)
      rw [← hHit]
      exact (admittedRay_endpoint_mem_raySheet had).2)
    have hRead : H.sphereRayEndpoint R t (Ray c) = Φ (P c 0,F c) := by
      rw [hcr.2.1,hF]
      exact hHit
    refine ⟨had,?_,hRead,?_⟩
    · rw [hHit]
      exact hV q hq
    · rw [hF,hcr.2.1,hQ]
  refine ⟨H.actualBeamBox_openCell_measurable hs a hC hW,?_,?_,?_⟩
  · exact H.actualOpenRay_graphProject_injOn hs a D F (fun c => P c 0) Φ b
      (fun _ hc => hc.1) (fun _ hc => hc.2.1)
      (fun c hc => (hReads c hc).2.2.2.symm) (fun c hc => (hReads c hc).2.2.1)
  · apply measure_mono_null _ (H.actualBeamBox_critical_image_null (x₀:=x₀) (hR:=hR) (t:=t)
      hs a p z₀ L hW hChart)
    exact image_mono (fun _ hc => ⟨⟨hc.1.1,hc.1.2.1,hc.1.2.2.1⟩,hc.2⟩)
  · intro c hc
    have hh := hReads c hc
    have hp := hChart hc.2.2.1
    exact ⟨hh.1,hp,hh.2.1,hh.2.2.2,H.actualBeamBoxWrite_smooth hs a p z₀ L hc.1 hh.1 hp⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualBeamBox_openCell_geometry
