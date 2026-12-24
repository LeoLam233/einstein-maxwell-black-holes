import TOD6_OTHER_END_ACTUAL_LABELS_SAME_MARKED_COORDINATES_CONTINUOUS_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- An arbitrary open Euclidean room in a genuinely marked original end
cuts out exactly the indicated part of the same embedded physical cut.
No conclusion about the compactness of the complementary cut is used. -/
theorem ClassificationInput.other_end_actual_marked_room_is_exact_on_original_cut
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (V : Set SpaceModel) (hV : IsOpen V) (hF : V ⊆ {y | E.R₀ < ‖y‖}) :
    ∃ W : Set M, IsOpen W ∧ range H.cut.inclusion ∩ W = E.ι '' V := by
  let B : Set S := E.site ∩ E.cutChartInverse ⁻¹' V
  let B' : Set E.site := (fun z => E.cutChartInverse z.val) ⁻¹' V
  have hCont : Continuous (fun z : E.site => E.cutChartInverse z.val) :=
    continuousOn_iff_continuous_domRestrict.mp E.chartInverseSmooth.continuousOn
  have hBo : IsOpen B' := hV.preimage hCont
  obtain ⟨A,hAo,hA⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hBo
  have hB : IsOpen B := by
    have he : B = E.site ∩ A := by
      ext y
      constructor
      · intro hy
        have hy' : (⟨y,hy.1⟩ : E.site) ∈ B' := hy.2
        exact ⟨hy.1,by rwa [←hA] at hy'⟩
      · intro hy
        have hy' : (⟨y,hy.1⟩ : E.site) ∈ (Subtype.val : E.site → S) ⁻¹' A := hy.2
        rw [hA] at hy'
        exact ⟨hy.1,hy'⟩
    rw [he]
    exact E.site_open.inter hAo
  obtain ⟨W,hWo,hW⟩ := H.cut.embedding.isInducing.isOpen_iff.mp hB
  refine ⟨W,hWo,?_⟩
  ext p
  constructor
  · rintro ⟨⟨y,rfl⟩,hy⟩
    have hy' : y ∈ B := by
      rw [←hW]
      exact hy
    let z := E.cutChartInverse y
    have hz : z ∈ V := hy'.2
    refine ⟨z,hz,?_⟩
    exact (E.sameCut (hF hz)).trans (congrArg H.cut.inclusion (E.chartRight hy'.1))
  · rintro ⟨z,hz,rfl⟩
    have hZ := E.sameCut (hF hz)
    have hY : E.cutChart z ∈ B := ⟨E.chartTo (hF hz),by
      change E.cutChartInverse (E.cutChart z) ∈ V
      rwa [E.chartLeft (hF hz)]⟩
    refine ⟨⟨E.cutChart z,hZ.symm⟩,?_⟩
    rw [hZ]
    rw [←hW] at hY
    exact hY

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_marked_room_is_exact_on_original_cut
