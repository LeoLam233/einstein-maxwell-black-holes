import NULL_AREA_ACTUAL_VOLUME_STATIONARY_PIECE_R4

open Set Filter Function MeasureTheory
open scoped Topology Manifold
namespace EMClassification
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]

namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))

/-- Global stationary invariance of the actual spacetime measure, by
a disjoint Borel refinement of charts on source and physical image. -/
theorem actualLorentzVolume_stationary_image (t : ℝ) (A : Set M)
    (hA : MeasurableSet A) :
    H.actualLorentzVolume (H.flow.eval t '' A) = H.actualLorentzVolume A := by
  let _ : Nonempty M := ⟨H.selectedEnd.ι 0⟩
  let _ : SecondCountableTopology M := H.secondCountable
  let e := H.actualStationaryHomeomorph t
  let U := fun p : M => (extChartAt STModel p).source ∩
    e ⁻¹' (extChartAt STModel (e p)).source
  have hu (p : M) : IsOpen (U p) :=
    (isOpen_extChartAt_source p).inter ((isOpen_extChartAt_source (e p)).preimage e.continuous)
  have hcover : univ ⊆ ⋃ p, U p := fun p _ =>
    mem_iUnion.mpr ⟨p,mem_extChartAt_source p,mem_extChartAt_source (e p)⟩
  obtain ⟨seq,hseq⟩ := isLindelof_univ.indexed_countable_subcover U hu hcover
  obtain ⟨P,hP,hs,hd,hunion⟩ := rayFlux_disjoint_borel_pieces A
    (U ∘ seq) hA (fun n => (hu (seq n)).measurableSet)
    (fun x _ => hseq (mem_univ x))
  have hi (n : ℕ) : MeasurableSet (e '' P n) :=
    e.toMeasurableEquiv.measurableSet_image.mpr (hP n)
  have hdi : Pairwise (Disjoint on fun n => e '' P n) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
    have hxy := e.injective (hxz.trans hyz.symm)
    exact disjoint_left.mp (hd hij) hx (hxy.symm ▸ hy)
  change H.actualLorentzVolume (e '' A) = _
  rw [← hunion,image_iUnion,measure_iUnion hdi hi,measure_iUnion hd hP]
  apply tsum_congr
  intro n
  exact H.actualLorentzVolume_stationary_piece t (seq n) (e (seq n))
    (hP n) (fun _ hx => (hs n hx).1) (fun _ hx => (hs n hx).2)

theorem actualLorentzVolume_stationary (t : ℝ) :
    MeasurePreserving (H.flow.eval t) H.actualLorentzVolume H.actualLorentzVolume := by
  let e := H.actualStationaryHomeomorph t
  have he : Measurable (H.flow.eval t) := e.continuous.measurable
  refine ⟨he,?_⟩
  ext A hA
  rw [Measure.map_apply he hA]
  have h := H.actualLorentzVolume_stationary_image t (e ⁻¹' A) (e.continuous.measurable hA)
  have heq : e '' (e ⁻¹' A) = A := image_preimage_eq A e.surjective
  change H.actualLorentzVolume (e '' (e ⁻¹' A)) = _ at h
  rw [heq] at h
  exact h.symm

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualLorentzVolume_stationary_image
#print axioms EMClassification.ClassificationInput.actualLorentzVolume_stationary
