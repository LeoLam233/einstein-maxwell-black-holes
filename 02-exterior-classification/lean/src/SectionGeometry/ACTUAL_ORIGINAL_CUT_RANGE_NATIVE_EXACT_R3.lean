import TOD4_S1_ACTUAL_ORIGINAL_CUT_NATIVE_TIMELIKE_BOX_R4
import TOD4_S1_ACTUAL_AMBIENT_ROOM_READS_WHOLE_CUT

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Exact ordinary cut-side defining coordinate for the original
embedded spacelike cut. The image membership on the right is for the
whole original inclusion, not a subset selected by this chart. -/
theorem ClassificationInput.actualS1_original_cut_native_room_reads_whole_cut
    (H : ClassificationInput (M:=M) (S:=S)) (x : S) :
    let p := H.cut.inclusion x
    let e := extChartAt CutModel x
    let d := extChartAt STModel p
    let v := chartForward p p (H.timeDirection p)
    ∃ E : OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel,
      (0,e x)∈E.source ∧ E (0,e x)=d p ∧
      EqOn E (fun a=>a.1 • v+d (H.cut.inclusion (e.symm a.2))) E.source ∧
      (∀ᶠ y in 𝓝 p, d y∈E.target ∧
        (y∈range H.cut.inclusion ↔ (E.symm (d y)).1=0)) := by
  dsimp only
  let p := H.cut.inclusion x
  let e := extChartAt CutModel x
  let d := extChartAt STModel p
  obtain ⟨E,X,F,M,V⟩ := H.actualS1_original_cut_has_native_timelike_box x
  have hx : x∈e.source := mem_extChartAt_source x
  have hp : p∈d.source := mem_extChartAt_source p
  have Dc : ContinuousAt d p :=
    (continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hp)
  have Ec : ContinuousAt e x :=
    (continuousOn_extChartAt x).continuousAt ((isOpen_extChartAt_source x).mem_nhds hx)
  have DB : ∀ᶠ y in 𝓝 p,d.symm (d y)=y :=
    ((isOpen_extChartAt_source p).eventually_mem hp).mono (fun _=>d.left_inv)
  have inside : ∀ᶠ z in 𝓝 x,(0,e z)∈E.source ∧ E (0,e z)=d (H.cut.inclusion z) := by
    filter_upwards [Ec.tendsto.eventually V,
      (isOpen_extChartAt_source x).eventually_mem hx] with z Z Hz
    refine ⟨Z.1,?_⟩
    rw [M Z.1]
    change (0:ℝ) • chartForward p p (H.timeDirection p) +
      d (H.cut.inclusion (e.symm (e z))) = d (H.cut.inclusion z)
    rw [zero_smul,zero_add,e.left_inv Hz]
  have axis : ∀ᶠ y in 𝓝 (e x),d.symm (E (0,y))∈range H.cut.inclusion :=
    V.mono (fun y Y=>⟨e.symm y,Y.2.symm⟩)
  exact ⟨E,X,F,M,Tod4.actualS1_same_ambient_room_reads_entire_embedded_cut_germ
    H.cut.inclusion H.cut.embedding x e d d.symm Dc DB E X F inside axis⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_original_cut_native_room_reads_whole_cut