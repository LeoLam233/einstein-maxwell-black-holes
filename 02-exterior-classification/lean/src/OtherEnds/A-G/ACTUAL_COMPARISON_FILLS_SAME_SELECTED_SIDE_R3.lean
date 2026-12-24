import TOD6_OTHER_END_ACTUAL_SELECTED_CLOSED_TAIL_AMBIENT_R3
import DOC_ACTUAL_FAR_ORBIT_TAIL_PATH_CONNECTED
import TOD6_OTHER_END_ACTUAL_CONNECTED_MARKING_MATCHES_ONE_SITE
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- Once a true comparison site has left the fixed original selected
sphere, its connected remote tail cannot partially enter the selected
closed tail. A single common physical point fixes its side. -/
theorem ClassificationInput.other_end_actual_comparison_far_tail_fills_same_selected_side
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (r b : ℝ) (hr : H.R < r) (hb : E.R₀ < b)
    (hClosed : IsClosed (H.selectedEnd.ι '' {x : SpaceModel | r ≤ ‖x‖}))
    (hNo : Disjoint (endTail E.ι b) (H.selectedEnd.ι '' {x : SpaceModel | ‖x‖ = r}))
    (hHit : (endTail E.ι b ∩ endTail H.selectedEnd.ι r).Nonempty) :
    endTail E.ι b ⊆ endTail H.selectedEnd.ι r := by
  let A := H.selectedEnd
  let T : Set S := E.cutChart '' {x : SpaceModel | b < ‖x‖}
  let P : Set S := A.site ∩ {p | r < ‖A.cutChartInverse p‖}
  let Q : Set S := (H.cut.inclusion ⁻¹' (A.ι '' {x : SpaceModel | r ≤ ‖x‖}))ᶜ
  have hP : IsOpen P := by
    exact A.chartInverseSmooth.continuousOn.norm.isOpen_inter_preimage A.site_open
      (isOpen_lt continuous_const continuous_id)
  have hQ : IsOpen Q := (hClosed.preimage H.cut.smooth.continuous).isOpen_compl
  have hAr : A.R₀ < r := H.beyond_original_radius.trans hr
  have hRead (p : S) (hp : p ∈ P) : H.cut.inclusion p ∈ endTail A.ι r := by
    let x := A.cutChartInverse p
    have hx : r < ‖x‖ := hp.2
    refine ⟨x,hx,?_⟩
    rw [A.sameCut (hAr.trans hx),Function.comp_apply,A.chartRight hp.1]
  have hDis : Disjoint P Q := Set.disjoint_left.mpr fun p hP hQ => by
    obtain ⟨x,hx,hEq⟩ := hRead p hP
    exact hQ ⟨x,(show r < ‖x‖ from hx).le,hEq⟩
  have hCov : T ⊆ P ∪ Q := by
    rintro p ⟨x,hx,rfl⟩
    by_cases h : H.cut.inclusion (E.cutChart x) ∈ A.ι '' {u : SpaceModel | r ≤ ‖u‖}
    · left
      obtain ⟨u,hu,he⟩ := h
      change r ≤ ‖u‖ at hu
      have hs : r < ‖u‖ := by
        rcases hu.lt_or_eq with h|h
        · exact h
        · have hz : H.cut.inclusion (E.cutChart x) ∈ endTail E.ι b :=
            ⟨x,hx,E.sameCut (hb.trans hx)⟩
          exact False.elim (Set.disjoint_left.mp hNo hz ⟨u,h.symm,he⟩)
      have hCut : A.cutChart u = E.cutChart x :=
        H.cut.embedding.injective ((A.sameCut (hAr.trans hs)).symm.trans he)
      rw [←hCut]
      refine ⟨A.chartTo (hAr.trans hs),?_⟩
      change r < ‖A.cutChartInverse (A.cutChart u)‖
      rwa [A.chartLeft (hAr.trans hs)]
    · exact Or.inr h
  have hPath : IsPathConnected {x : SpaceModel | b < ‖x‖} := actualFarSpatialTail_pathConnected b (E.R₀_pos.trans hb).le
  have hTC : IsPreconnected T :=
    hPath.isConnected.isPreconnected.image E.cutChart
      (E.chartSmooth.continuousOn.mono (fun _ hx => hb.trans hx))
  have hTP : T ⊆ P := by
    rcases hTC.subset_or_subset hP hQ hDis hCov with h|h
    · exact h
    · obtain ⟨p,⟨x,hx,hxp⟩,y,hy,hyp⟩ := hHit
      have hq := h (show E.cutChart x ∈ T from ⟨x,hx,rfl⟩)
      exfalso
      exact hq ⟨y,(show r < ‖y‖ from hy).le,hyp.trans (hxp.symm.trans (E.sameCut (hb.trans hx)))⟩
  rintro p ⟨x,hx,rfl⟩
  rw [E.sameCut (hb.trans hx)]
  exact hRead _ (hTP ⟨x,hx,rfl⟩)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_comparison_far_tail_fills_same_selected_side


