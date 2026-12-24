import DOC_ACTUAL_FLOWBOX_SATURATED_MAP_R2

open Set
open scoped Manifold ContDiff
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ActualOrbitSliceData.translated_inverse_smooth
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    (D : ActualOrbitSliceData H x i hi) (τ : ℝ) :
    ∃ U : Set M, IsOpen U ∧
      ∃ u : M → ℝ × (actualFlowboxCoordinate i).ker,
        ContMDiffOn STModel 𝓘(ℝ,ℝ × (actualFlowboxCoordinate i).ker) ∞ u U ∧
        ∀ a : ℝ × D.patch, (a.1 - τ) ∈ Ioo (-D.radius) D.radius →
          (D.saturatedMap a).val ∈ U ∧ u (D.saturatedMap a).val = (a.1 - τ,a.2.val) := by
  let L := (actualFlowboxCoordinate i).ker
  let e := extChartAt STModel x.val
  let f := H.actualFlowboxLocal x i hi
  let Ω : Set M := e.source ∩ e ⁻¹' (f '' D.W)
  let U : Set M := (H.flow.eval (-τ)) ⁻¹' Ω
  let G : M → SpaceTimeModel := fun y => e (H.flow.eval (-τ) y)
  let u : M → ℝ × L := fun y => f.symm (G y)
  have hΩ : IsOpen Ω := (continuousOn_extChartAt x.val).isOpen_inter_preimage
    (isOpen_extChartAt_source x.val) D.image_open
  have hφ := (H.metric_stationary (-τ)).1
  have hU : IsOpen U := hΩ.preimage hφ.continuous
  have hchart : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞ e
      (chartAt SpaceTimeModel x.val).source := contMDiffOn_extChartAt
  have hG : ContMDiffOn STModel 𝓘(ℝ,SpaceTimeModel) ∞ G U := by
    have hm : MapsTo (H.flow.eval (-τ)) U (chartAt SpaceTimeModel x.val).source := by
      intro y hy
      have hh : H.flow.eval (-τ) y ∈ e.source := hy.1
      have hh' : H.flow.eval (-τ) y ∈ (chartAt SpaceTimeModel x.val).source := by
        simpa only [e,extChartAt_source] using hh
      exact Set.mem_preimage.mpr hh'
    exact hchart.comp hφ.contMDiffOn hm
  have hinv : ContMDiffOn 𝓘(ℝ,SpaceTimeModel) 𝓘(ℝ,ℝ × L) ∞ f.symm (f '' D.W) :=
    contMDiffOn_iff_contDiffOn.mpr D.inverse_smooth
  have hu : ContMDiffOn STModel 𝓘(ℝ,ℝ × L) ∞ u U := hinv.comp hG (fun _ hy => hy.2)
  refine ⟨U,hU,u,hu,?_⟩
  intro a ha
  let z : ℝ × L := (a.1 - τ,a.2.val)
  have hb := D.physicalBox (a.1 - τ) ha a.2.val a.2.property
  have hflow : H.flow.eval (-τ) (D.saturatedMap a).val =
      H.flow.eval z.1 (e.symm (e x.val + (z.2 : SpaceTimeModel))) := by
    change H.flow.eval (-τ) (H.flow.eval a.1 (H.actualFlowboxZeroSlice x i a.2.val).val) =
      H.flow.eval (a.1 - τ) (e.symm (e x.val + (a.2.val : SpaceTimeModel)))
    rw [D.readback a.2.val a.2.property, ← H.flow.add, sub_eq_add_neg, add_comm a.1]
  have hf : f z = G (D.saturatedMap a).val :=
    (H.actualFlowboxLocal_apply x i hi z).trans (congrArg (fun y => e y) hflow.symm)
  have hs : H.flow.eval (-τ) (D.saturatedMap a).val ∈ e.source := by
    rw [hflow]
    exact hb.2.2.2.2.1
  refine ⟨⟨hs,⟨z,hb.2.2.2.2.2,hf⟩⟩,?_⟩
  calc
    u (D.saturatedMap a).val = f.symm (f z) := congrArg (fun y => f.symm y) hf.symm
    _ = z := f.left_inv hb.1

end EMClassification

#print axioms EMClassification.ActualOrbitSliceData.translated_inverse_smooth
