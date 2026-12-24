import DOC_ACTUAL_FLOWBOX_FIXED_SLICE_CHART

open Set
open scoped Manifold
namespace EMClassification
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ActualOrbitSliceData.central_image_open
    {H : ClassificationInput (M:=M) (S:=S)} {x : H.outside} {i : Fin 4}
    {hi : actualFlowboxCoordinate i (H.actualFlowboxChartVelocity x) ≠ 0}
    (D : ActualOrbitSliceData H x i hi)
    {B : Set (ℝ × (actualFlowboxCoordinate i).ker)}
    (hB : IsOpen B) (hb : B ⊆ Ioo (-D.radius) D.radius ×ˢ D.patch) :
    IsOpen ((fun a : ℝ × (actualFlowboxCoordinate i).ker =>
      H.flow.eval a.1 ((extChartAt STModel x.val).symm
        (extChartAt STModel x.val x.val + (a.2 : SpaceTimeModel)))) '' B) := by
  let L := (actualFlowboxCoordinate i).ker
  let e := extChartAt STModel x.val
  let f := H.actualFlowboxLocal x i hi
  let Φ : ℝ × L → M := fun a => H.flow.eval a.1 (e.symm (e x.val + (a.2 : SpaceTimeModel)))
  have hdom (a : ℝ × L) (ha : a ∈ B) := D.physicalBox a.1 (hb ha).1 a.2 (hb ha).2
  have hD : IsOpen (f '' B) := f.isOpen_image_of_subset_source hB (fun a ha => (hdom a ha).1)
  have hval (a : ℝ × L) : f a = e (Φ a) := H.actualFlowboxLocal_apply x i hi a
  have hEq : Φ '' B = e.source ∩ e ⁻¹' (f '' B) := by
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(hdom a ha).2.2.2.2.1,⟨a,ha,hval a⟩⟩
    · rintro ⟨hy,⟨a,ha,hyf⟩⟩
      exact ⟨a,ha,e.injOn (hdom a ha).2.2.2.2.1 hy ((hval a).symm.trans hyf)⟩
  change IsOpen (Φ '' B)
  rw [hEq]
  exact (continuousOn_extChartAt x.val).isOpen_inter_preimage (isOpen_extChartAt_source x.val) hD

end EMClassification

#print axioms EMClassification.ActualOrbitSliceData.central_image_open
