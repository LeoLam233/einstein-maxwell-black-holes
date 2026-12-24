import TOD6_OTHER_END_ACTUAL_EPIGRAPH_ANCHOR_FROM_SAME_LABEL_CLOSURE_R2
import TOD6_OTHER_END_ACTUAL_MARKED_ROOM_EXACT_ON_ORIGINAL_CUT
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The entire strict physical epigraph goes into the same original
distinguished component. The ambient map need only be continuous on
the epigraph in the actual marked room. -/
theorem ClassificationInput.other_end_actual_epigraph_stays_in_same_cut_component
    (H : ClassificationInput (M:=M) (S:=S))
    {Y : Type*} [TopologicalSpace Y] (U : Set Y) (hU : IsPreconnected U) (a : Y → ℝ)
    (b c : ℝ) (hcb : c < b) (hna : ∀ y ∈ U, a y < c)
    (F : Y × ℝ → M) (hF : ContinuousOn F (originalWedgeEpigraph a U b))
    (hRange : MapsTo F (originalWedgeEpigraph a U b) (H.outside ∩ range H.cut.inclusion))
    (x₀ : H.outside) (q₀ : Y × ℝ) (hq₀ : q₀ ∈ originalWedgeEpigraph a U b)
    (hBase : ∃ p ∈ H.cutComponent x₀, p.val = F q₀) :
    ∀ q ∈ originalWedgeEpigraph a U b, ∃ p ∈ H.cutComponent x₀, p.val = F q := by
  classical
  let O := originalWedgeEpigraph a U b
  let C (q : Y × ℝ) : H.outside := if hq : q ∈ O then ⟨F q,(hRange hq).1⟩ else x₀
  have hEq (q : Y × ℝ) (hq : q ∈ O) : (C q).val = F q := by simp [C,hq]
  have hC : ContinuousOn C O := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    have he : ((Subtype.val : H.outside → M) ∘ O.domRestrict C) = O.domRestrict F :=
      funext fun q => hEq q q.property
    rw [he]
    exact continuousOn_iff_continuous_domRestrict.mp hF
  have hMap : MapsTo C O H.cutInExterior := by
    intro q hq
    change (C q).val ∈ range H.cut.inclusion
    rw [hEq q hq]
    exact (hRange hq).2
  obtain ⟨p,hP,hRead⟩ := hBase
  have hPq : C q₀ = p := Subtype.ext ((hEq q₀ hq₀).trans hRead.symm)
  have hAll := other_end_actual_buffered_cut_epigraph_in_same_component
    U hU a b c hcb hna C hC H.cutInExterior hMap x₀ q₀ hq₀ (hPq.symm ▸ hP)
  exact fun q hq => ⟨C q,hAll hq,hEq q hq⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_epigraph_stays_in_same_cut_component

