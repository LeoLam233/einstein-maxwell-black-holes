import DOC_ACTUAL_FLOWBOX_SMOOTH_ZERO_SLICE_R2

open Set
open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualFlowboxTransition_domain
    (H : ClassificationInput (M:=M) (S:=S)) (x y : H.outside)
    (i j : Fin 4) (hj : actualFlowboxCoordinate j (H.actualFlowboxChartVelocity y) ≠ 0)
    (τ : ℝ) (V₁ : Set (actualFlowboxCoordinate i).ker)
    (V₂ : Set (actualFlowboxCoordinate j).ker) (W₂ : Set (ℝ × (actualFlowboxCoordinate j).ker))
    (v₀ : (actualFlowboxCoordinate i).ker) (w₀ : (actualFlowboxCoordinate j).ker)
    (δ₂ : ℝ) (hδ₂ : 0 < δ₂) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hv₀ : v₀ ∈ V₁) (hw₀ : w₀ ∈ V₂)
    (hQ : IsOpen ((H.actualFlowboxLocal y j hj) '' W₂))
    (hQT : (H.actualFlowboxLocal y j hj) '' W₂ ⊆ (H.actualFlowboxLocal y j hj).target) :
    let e := extChartAt STModel x.val
    let d := extChartAt STModel y.val
    let C₁ := fun v : (actualFlowboxCoordinate i).ker => e.symm (e x.val + (v : SpaceTimeModel))
    let C₂ := fun v : (actualFlowboxCoordinate j).ker => d.symm (d y.val + (v : SpaceTimeModel))
    let f := H.actualFlowboxLocal y j hj
    let g := fun v => d (H.flow.eval τ (C₁ v))
    let u := fun v => f.symm (g v)
    (∀ v ∈ V₁, e x.val + (v : SpaceTimeModel) ∈ e.target) →
    (∀ t ∈ Ioo (-δ₂) δ₂, ∀ v ∈ V₂, (t,v) ∈ W₂ ∧ (t,v) ∈ f.source ∧
      H.flow.eval t (C₂ v) ∈ d.source) →
    H.flow.eval τ (C₁ v₀) = C₂ w₀ →
    ∃ O ⊆ V₁, IsOpen O ∧ v₀ ∈ O ∧
      (∀ v ∈ O, H.flow.eval τ (C₁ v) ∈ d.source) ∧ MapsTo g O (f '' W₂) ∧
      MapsTo u O (Ioo (-δ₂) δ₂ ×ˢ V₂) := by
  dsimp only
  intro he hb hbase
  let e := extChartAt STModel x.val
  let d := extChartAt STModel y.val
  let L := (actualFlowboxCoordinate i).ker
  let A : L → SpaceTimeModel := fun v => e x.val + (v : SpaceTimeModel)
  let C₁ : L → M := fun v => e.symm (A v)
  let C₂ := fun v : (actualFlowboxCoordinate j).ker => d.symm (d y.val + (v : SpaceTimeModel))
  let f := H.actualFlowboxLocal y j hj
  let b : L → M := fun v => H.flow.eval τ (C₁ v)
  let g : L → SpaceTimeModel := fun v => d (b v)
  let u : L → ℝ × (actualFlowboxCoordinate j).ker := fun v => f.symm (g v)
  let P : Set L := V₁ ∩ b ⁻¹' d.source
  let Q : Set SpaceTimeModel := f '' W₂
  let N : Set L := P ∩ g ⁻¹' Q
  let B : Set (ℝ × (actualFlowboxCoordinate j).ker) := Ioo (-δ₂) δ₂ ×ˢ V₂
  have h0 : (0:ℝ) ∈ Ioo (-δ₂) δ₂ := ⟨neg_lt_zero.mpr hδ₂,hδ₂⟩
  have hw := hb 0 h0 w₀ hw₀
  have hA : Continuous A := continuous_const.add continuous_subtype_val
  have hC₁ : ContinuousOn C₁ V₁ :=
    (continuousOn_extChartAt_symm x.val).comp hA.continuousOn he
  have hτ : Continuous (H.flow.eval τ) := (H.metric_stationary τ).1.continuous
  have hbC : ContinuousOn b V₁ := hτ.comp_continuousOn hC₁
  have hP : IsOpen P := hbC.isOpen_inter_preimage hV₁ (isOpen_extChartAt_source y.val)
  have hb0 : b v₀ = C₂ w₀ := hbase
  have hp0 : v₀ ∈ P := by
    refine ⟨hv₀,?_⟩
    change b v₀ ∈ d.source
    rw [hb0]
    simpa only [H.flow.zero] using hw.2.2
  have hgC : ContinuousOn g P := (continuousOn_extChartAt y.val).comp
    (hbC.mono (fun _ ha => ha.1)) (fun _ ha => ha.2)
  have hg0 : g v₀ = f (0,w₀) := by
    change d (b v₀) = f (0,w₀)
    rw [hb0]
    change d (C₂ w₀) = (H.actualFlowboxLocal y j hj) (0,w₀)
    rw [H.actualFlowboxLocal_apply]
    change d (C₂ w₀) = d (H.flow.eval 0 (C₂ w₀))
    rw [H.flow.zero]
  have hN : IsOpen N := hgC.isOpen_inter_preimage hP hQ
  have hn0 : v₀ ∈ N := ⟨hp0,⟨(0,w₀),hw.1,hg0.symm⟩⟩
  have hU : ContinuousOn u N := f.continuousOn_symm.comp
    (hgC.mono (fun _ ha => ha.1)) (fun _ hv => hQT hv.2)
  have hu0 : u v₀ = (0,w₀) := by
    change f.symm (g v₀) = _
    rw [hg0]
    exact f.left_inv hw.2.1
  let O : Set L := N ∩ u ⁻¹' B
  have hO : IsOpen O := hU.isOpen_inter_preimage hN (isOpen_Ioo.prod hV₂)
  have ho0 : v₀ ∈ O := by
    refine ⟨hn0,?_⟩
    change u v₀ ∈ B
    rw [hu0]
    exact ⟨h0,hw₀⟩
  exact ⟨O,(fun _ hv => hv.1.1.1),hO,ho0,(fun _ hv => hv.1.1.2),
    (fun _ hv => hv.1.2),(fun _ hv => hv.2)⟩
end EMClassification

#print axioms EMClassification.ClassificationInput.actualFlowboxTransition_domain
