import TOD6_HORIZON_ACTUAL_SEPARATED_EXTERIOR_SIDE_WINDOW_HOMEOMORPH
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Lift the whole physical projected section into the original
separated-label space. Equality at its center uses the same basepoint
and the same original side filter. -/
theorem other_end_actual_original_projected_section_lifts_to_same_labels
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {sheets : X → Set (Set X)} (W A : Set X) (U : Set Y)
    (hA : ∀ x ∈ closure A ∩ W, A ∈ sheets x)
    (g : Y → X) (hG : ContinuousOn g U) (hRange : MapsTo g U (closure A ∩ W))
    (p : Y) (hp : p ∈ U) (l : OriginalExteriorSideGerm sheets)
    (hl : l.point = g p) (hGerm : l.germ = 𝓝[A] (g p)) :
    ∃ L : Y → OriginalExteriorSideGerm sheets, ContinuousOn L U ∧ L p = l ∧
      ∀ y ∈ U, (L y).point = g y ∧ (L y).germ = 𝓝[A] (g y) := by
  classical
  let q : U → (closure A ∩ W : Set X) := fun y => ⟨g y,hRange y.property⟩
  have hq : Continuous q := (continuousOn_iff_continuous_domRestrict.mp hG).subtype_mk _
  let S : U → OriginalExteriorSideGerm sheets := (OriginalExteriorSideGerm.sideSection A W hA) ∘ q
  have hS : Continuous S := (OriginalExteriorSideGerm.section_continuous A W hA).comp hq
  let L (y : Y) : OriginalExteriorSideGerm sheets := if hy : y ∈ U then S ⟨y,hy⟩ else l
  have hL (y : Y) (hy : y ∈ U) : L y = S ⟨y,hy⟩ := by simp [L,hy]
  have hRead (y : Y) (hy : y ∈ U) : (L y).point = g y ∧ (L y).germ = 𝓝[A] (g y) := by
    rw [hL y hy]
    exact ⟨rfl,rfl⟩
  refine ⟨L,continuousOn_iff_continuous_domRestrict.mpr ?_,?_,hRead⟩
  · have he : U.domRestrict L = S := funext fun y => hL y y.property
    rwa [he]
  · obtain ⟨hp₁,hp₂⟩ := hRead p hp
    have h1 : (L p).point = l.point := hp₁.trans hl.symm
    have h2 : (L p).germ = l.germ := hp₂.trans hGerm.symm
    exact (by
      intro a b ha hb
      rcases a with ⟨pa,ga,ha'⟩
      rcases b with ⟨pb,gb,hb'⟩
      change pa = pb at ha
      change ga = gb at hb
      cases ha
      cases hb
      rfl : ∀ a b : OriginalExteriorSideGerm sheets,
        a.point = b.point → a.germ = b.germ → a=b) (L p) l h1 h2

end
end EMClassification
#print axioms EMClassification.other_end_actual_original_projected_section_lifts_to_same_labels
