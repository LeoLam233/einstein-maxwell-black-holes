import TOD6_ACTUAL_CUTOFF_FLUX_DEF
import TOD6_ACTUAL_GRAPH_CUTOFF_LABEL_SUMS
import TOD6_ACTUAL_PARTITION_GRAPH_INTEGRAL_R2

open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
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

theorem actualCutoffFluxLabels_at_graph {x₀ : H.outside}
    {R : ℝ} {hR : H.R < R} {t : ℝ} (hs : H.GoodSphere R)
    (a : ℕ → ActualEndUnitSphere) (C : ℕ → Set ActualEndUnitSphere)
    (hC : ∀ n, C n ⊆ (extChartAt LabelPlaneModel (a n)).source)
    (hmC : ∀ n, MeasurableSet (C n)) (hCd : Pairwise (Disjoint on C))
    (hCov : (⋃ n, C n) = univ)
    (p : M) (z₀ : SpaceTimeModel) (L : SpaceTimeModel ≃L[ℝ] SpaceTimeModel)
    {A : Set (ℝ × SpaceModel)} (hA : IsOpen A) {W : Set M}
    (hW : MeasurableSet W) (hU : W ⊆ H.rayRegion R)
    {b : SpaceModel → ℝ} {K : NNReal} (hb : LipschitzWith K b)
    {b₀ b₁ : ℝ} (hB : ∀ y, b y ∈ Icc b₀ b₁)
    (hBox : let e := extChartAt STModel p
      let J := fluxBoxFrame 1 (by norm_num)
      let Φ := fun q : ℝ × SpaceModel => e.symm (z₀+L (J q))
      W ⊆ Φ '' A ∧
      (∀ q ∈ A, z₀+L (J q) ∈ e.target) ∧
      (∀ q ∈ A, Φ q ∈ frontier (H.spherePast hR t) ↔ q.1 = b q.2) ∧
      (∀ q ∈ A, FutureTimelike H.g H.timeDirection (Φ q)
        (chartBackward p (Φ q) (L (eAxis 0)))))
    (hPast : let J := fluxBoxFrame 1 (by norm_num)
      ∀ q ∈ A, (extChartAt STModel p).symm (z₀+L (J q)) ∈ H.spherePast hR t ↔ q.1 < b q.2)
    {w φ : M → ℝ} (hw : ContMDiff STModel 𝓘(ℝ) ∞ w) (hφ : ContMDiff STModel 𝓘(ℝ) ∞ φ)
    (hK : HasCompactSupport w) (hSupp : tsupport w ⊆ W) :
    H.ActualCutoffFluxLabels hR x₀ t a C W w φ := by
  let e := extChartAt STModel p
  let J := fluxBoxFrame 1 (by norm_num)
  let F := L.toHomeomorph.trans (Homeomorph.addLeft z₀)
  let X := e.symm ∘ F
  let Φ := X ∘ J
  obtain ⟨hWBox,hMap,hFront,hFuture⟩ := hBox
  have hSrcW : W ⊆ e.source := by
    intro y hy
    obtain ⟨q,hq,rfl⟩ := hWBox hy
    exact e.map_target (hMap q hq)
  have hSide (z : SpaceTimeModel) (hz : z ∈ F.symm '' (e '' tsupport w)) :
      X z ∈ H.spherePast hR t ↔ z 0 < b (nullAreaGraphProjection z) := by
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hz
    obtain ⟨q,hq,hxq⟩ := hWBox (hSupp hx)
    have hv : x = Φ q := hxq.symm
    have he : e x = F (J q) := by
      rw [hv]
      exact e.right_inv (hMap q hq)
    rw [he,F.symm_apply_apply]
    change Φ q ∈ H.spherePast hR t ↔ (J q) 0 < b (nullAreaGraphProjection (J q))
    rw [(nullArea_fluxBoxFrame_one_coords q.1 q.2).1,(nullArea_fluxBoxFrame_one_coords q.1 q.2).2]
    exact hPast q hq
  have hi := H.actualNullAreaPartitionDivergence_graphIntegral hw hφ hK p z₀ L
    (H.upperPast_open _).measurableSet (hSupp.trans hSrcW) hb hB hSide
  obtain ⟨hI,hS,_⟩ := H.actualGraphBox_cutoff_flux_label_sums (x₀:=x₀)
    hs a C hC hmC hCd hCov p z₀ L hA hW hU hb ⟨hWBox,hMap,hFront,hFuture⟩ hw hφ hK hSupp
  refine ⟨hI,?_⟩
  let D := fun n => H.actualBeamBox_openCell (x₀:=x₀) hR t (a n) (C n) W
  let cost := fun n => H.actualBeamBox_cutoffCost R t (a n) w φ
  change HasSum (fun n => ∫ c in D n, cost n c)
    (∫ q in H.upperPast (range (H.sphereAt hR t)), H.actualNullAreaPartitionDivergence w φ q ∂H.actualLorentzVolume)
  exact hi.symm ▸ hS

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualCutoffFluxLabels_at_graph
