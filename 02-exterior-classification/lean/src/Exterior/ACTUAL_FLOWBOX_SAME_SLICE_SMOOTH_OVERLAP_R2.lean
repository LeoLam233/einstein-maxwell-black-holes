import DOC_ACTUAL_FLOWBOX_ACTUAL_SLICE_DATA
import DOC_ACTUAL_FLOWBOX_FIXED_TIME_TRANSITION_DOMAIN
import DOC_ACTUAL_FLOWBOX_FIXED_TIME_TRANSITION_READ_R3

open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ActualOrbitSliceData.smooth_overlap
    {H : ClassificationInput (M:=M) (S:=S)} {x y : H.outside} {i j : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    {hj : actualFlowboxCoordinate j (H.actualFlowboxChartVelocity y) ≠ 0}
    (D₁ : ActualOrbitSliceData H x i hi) (D₂ : ActualOrbitSliceData H y j hj)
    {v₀ : (actualFlowboxCoordinate i).ker} {w₀ : (actualFlowboxCoordinate j).ker}
    (hv₀ : v₀ ∈ D₁.patch) (hw₀ : w₀ ∈ D₂.patch)
    (hπ : Quotient.mk (orbitSetoid H.flow H.outside) (H.actualFlowboxZeroSlice x i v₀) =
      Quotient.mk (orbitSetoid H.flow H.outside) (H.actualFlowboxZeroSlice y j w₀)) :
    ∃ O ⊆ D₁.patch, IsOpen O ∧ v₀ ∈ O ∧
      ∃ ψ : (actualFlowboxCoordinate i).ker → (actualFlowboxCoordinate j).ker,
        MapsTo ψ O D₂.patch ∧ ContDiffOn ℝ ∞ ψ O ∧ ψ v₀ = w₀ ∧
        ∀ v ∈ O,
          Quotient.mk (orbitSetoid H.flow H.outside) (H.actualFlowboxZeroSlice x i v) =
          Quotient.mk (orbitSetoid H.flow H.outside) (H.actualFlowboxZeroSlice y j (ψ v)) := by
  let e := extChartAt STModel x.val
  let d := extChartAt STModel y.val
  let L₁ := (actualFlowboxCoordinate i).ker
  let L₂ := (actualFlowboxCoordinate j).ker
  let C₁ : L₁ → M := fun v => e.symm (e x.val + (v : SpaceTimeModel))
  let C₂ : L₂ → M := fun v => d.symm (d y.val + (v : SpaceTimeModel))
  let f := H.actualFlowboxLocal y j hj
  have htime : (0 : ℝ) ∈ Ioo (-D₁.radius) D₁.radius :=
    ⟨neg_lt_zero.mpr D₁.radius_pos,D₁.radius_pos⟩
  obtain ⟨τ,hτ⟩ := Quotient.exact hπ
  have hbase : H.flow.eval τ (C₁ v₀) = C₂ w₀ := by
    change H.flow.eval τ (H.actualFlowboxZeroSlice x i v₀).val =
      (H.actualFlowboxZeroSlice y j w₀).val at hτ
    rw [D₁.readback v₀ hv₀,D₂.readback w₀ hw₀] at hτ
    exact hτ
  obtain ⟨O,hOV,hO,hvO,hd,hg,hu⟩ :=
    H.actualFlowboxTransition_domain x y i j hj τ D₁.patch D₂.patch D₂.W v₀ w₀
      D₂.radius D₂.radius_pos D₁.patch_open D₂.patch_open hv₀ hw₀ D₂.image_open D₂.image_target
      (fun v hv => (D₁.physicalBox 0 htime v hv).2.1)
      (fun t ht w hw => by
        have hbox := D₂.physicalBox t ht w hw
        exact ⟨hbox.2.2.2.2.2,hbox.1,hbox.2.2.2.2.1⟩) hbase
  let u : L₁ → ℝ × L₂ := fun v => f.symm (d (H.flow.eval τ (C₁ v)))
  have part (v : L₁) (hv : v ∈ O) : u v ∈ Ioo (-D₂.radius) D₂.radius ×ˢ D₂.patch := hu hv
  obtain ⟨hψ,hflow⟩ :=
    H.actualFlowboxTransition_read x y i j hj τ O (f '' D₂.W) D₂.inverse_smooth D₂.image_target
      (fun v hv => (D₁.physicalBox 0 htime v (hOV hv)).2.1) hd hg
      (fun v hv => (D₂.physicalBox (u v).1 (part v hv).1 (u v).2 (part v hv).2).2.2.2.2.1)
  have hquot (v : L₁) (hv : v ∈ O) :
      Quotient.mk (orbitSetoid H.flow H.outside) (H.actualFlowboxZeroSlice x i v) =
      Quotient.mk (orbitSetoid H.flow H.outside) (H.actualFlowboxZeroSlice y j (u v).2) := by
    apply Quotient.sound
    refine ⟨τ - (u v).1,?_⟩
    rw [D₁.readback v (hOV hv),D₂.readback (u v).2 (part v hv).2]
    exact hflow v hv
  have hCtr : (u v₀).2 = w₀ :=
    D₂.orbit_injective (part v₀ hvO).2 hw₀ ((hquot v₀ hvO).symm.trans hπ)
  refine ⟨O,hOV,hO,hvO,fun v => (u v).2,?_,hψ,hCtr,hquot⟩
  intro v hv
  exact (part v hv).2
end EMClassification

#print axioms EMClassification.ActualOrbitSliceData.smooth_overlap
