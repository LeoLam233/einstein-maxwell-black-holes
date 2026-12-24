import TOD6_OTHER_END_ACTUAL_EPIGRAPH_STAYS_IN_SAME_CUT_COMPONENT
import TOD6_OTHER_END_ACTUAL_SAME_ORIGINAL_LABEL_SECTION_LIFT_R3
import TOD6_OTHER_END_ACTUAL_VERTICAL_ROOT_LIFTS_TO_SAME_COMPONENT_CLOSURE
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput
variable (H : ClassificationInput (M:=M) (S:=S))
local notation "X" => OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)

/-- The local projected roots have one continuous lift to the closure
of the distinguished original component, and the same true strict
epigraph supplies an interior point above every one of those roots. -/
theorem other_end_actual_projected_root_lifts_and_covers_same_component
    (x₀ : H.outside)
    (q : X) (E W A : Set M) (hE : IsOpen E) (hA : IsOpen A)
    (hNE : q.point ∈ E) (hG : A ∈ q.germ)
    (hQ : q ∈ closure {l : X | ∃ p ∈ H.cutComponent x₀, p.val = l.point})
    (hPers : ∀ x ∈ W, A ∈ originalExteriorSideLabels H.outside x)
    (B : Set LabelPlane) (hB : IsPreconnected B)
    (a : LabelPlane → ℝ) (b c : ℝ) (hcb : c < b)
    (hUp : ∀ y ∈ B, a y < c) (F : LabelPlane × ℝ → M)
    (hF : ContinuousOn F (originalWedgeEpigraph a B b))
    (hRange : MapsTo F (originalWedgeEpigraph a B b) (H.outside ∩ range H.cut.inclusion))
    (hAnchor : ∀ p ∈ H.cutComponent x₀, p.val ∈ E ∩ A →
      p.val ∈ F '' originalWedgeEpigraph a B b)
    (z : LabelPlane) (hz : z ∈ B) (hBase : q.point = F (z,a z))
    (hGerm : q.germ = 𝓝[A] (F (z,a z)))
    (hCont : ContinuousOn (fun y => F (y,a y)) B)
    (hVert : ∀ y ∈ B, ContinuousOn (fun t => F (y,t)) (Icc (a y) c))
    (hRoom : ∀ y ∈ B, MapsTo (fun t => F (y,t)) (Icc (a y) c) (closure A ∩ W)) :
    ∃ L : LabelPlane → X, ContinuousOn L B ∧ L z = q ∧
      ∀ y ∈ B, (L y).point = F (y,a y) ∧ (L y).germ = 𝓝[A] (F (y,a y)) ∧
        L y ∈ closure {l : X | ∃ p ∈ H.cutComponent x₀, p.val = l.point} ∧
        ∃ p ∈ H.cutComponent x₀, p.val = F (y,c) := by
  let C : Set M := {x | ∃ p ∈ H.cutComponent x₀, p.val = x}
  have hCE : C ⊆ H.outside := by rintro _ ⟨p,_,rfl⟩; exact p.property
  have hAnc : (E ∩ A) ∩ C ⊆ F '' originalWedgeEpigraph a B b := by
    rintro _ ⟨hEA,p,hP,rfl⟩
    exact hAnchor p hP hEA
  obtain ⟨u,hu,hU⟩ := other_end_actual_epigraph_anchor_from_same_labelled_cut_closure
    H.outside A C hCE q hQ hA hG E hE hNE B a b F hAnc
  have hAll := H.other_end_actual_epigraph_stays_in_same_cut_component
    B hB a b c hcb hUp F hF hRange x₀ u hu hU
  obtain ⟨L,hL,hZ,hRead⟩ := other_end_actual_original_projected_section_lifts_to_same_labels
    W A B (fun x hx => hPers x hx.2) (fun y => F (y,a y)) hCont
    (fun y hy => hRoom y hy ⟨le_rfl,(hUp y hy).le⟩) z hz q hBase hGerm
  refine ⟨L,hL,hZ,?_⟩
  intro y hy
  obtain ⟨hyP,hyG⟩ := hRead y hy
  refine ⟨hyP,hyG,?_,hAll (y,c) ⟨hy,hUp y hy,hcb⟩⟩
  have he : (L y).germ = 𝓝[A] (L y).point := by rw [hyP,hyG]
  exact other_end_actual_vertical_root_keeps_same_labeled_closure A W C
    (fun x hx => hPers x hx.2) (a y) c (hUp y hy) (fun t => F (y,t))
    (hVert y hy) (hRoom y hy) (fun t ht => hAll (y,t) ⟨hy,ht.1,ht.2.trans hcb⟩)
    (L y) hyP.symm he

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_projected_root_lifts_and_covers_same_component
