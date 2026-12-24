import DOC_ACTUAL_PATHCLASS_COVER_FIBERS_R3

open Set

namespace EMClassification

variable {X : Type*} [TopologicalSpace X]

def actualPathInSubtype (U : Set X) {a b : U}
    (p : Path a.val b.val) (hp : ∀ t, p t ∈ U) : Path a b where
  toFun t := ⟨p t,hp t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

/-- Chart legs compared in an actual simply connected subchart really
have the same ambient path class. The given paths are not replaced. -/
theorem actualPath_homotopic_of_in_simplyConnected
    (U : Set X) [SimplyConnectedSpace U] {a b : U}
    (p q : Path a.val b.val) (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) :
    Path.Homotopic p q := by
  let p' := actualPathInSubtype U p hp
  let q' := actualPathInSubtype U q hq
  have h := (SimplyConnectedSpace.paths_homotopic p' q').map
    (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X))
  have he₁ : p'.map continuous_subtype_val = p := by ext t; rfl
  have he₂ : q'.map continuous_subtype_val = q := by ext t; rfl
  rwa [he₁,he₂] at h

/-- On a small actual overlap, following the small chart leg before or
after translating the sheet label is one and the same path class. -/
theorem actualPathClass_overlap_translate
    {x₀ u y z : X} (a : Path.Homotopic.Quotient x₀ u)
    (uv : Path.Homotopic.Quotient u y) (uz : Path.Homotopic.Quotient u z)
    (wz : Path.Homotopic.Quotient y z) (hh : uv.trans wz=uz) :
    (a.trans uv).trans wz=a.trans uz := by
  rw [Path.Homotopic.Quotient.trans_assoc,hh]

/-- Apply the overlap identity to the actual chosen true paths. The small
chart leg is considered inside the larger simply connected actual
chart, so the comparison is a real homotopy rel endpoints. -/
theorem actualPathClass_overlap_from_paths
    (U : Set X) [SimplyConnectedSpace U] {x₀ u y z : X} (hu : u ∈ U) (hz : z ∈ U)
    (a : Path.Homotopic.Quotient x₀ u)
    (p : Path u y) (q : Path y z) (r : Path u z)
    (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) (hr : ∀ t, r t ∈ U) :
    (a.trans (Path.Homotopic.Quotient.mk p)).trans (Path.Homotopic.Quotient.mk q) =
      a.trans (Path.Homotopic.Quotient.mk r) := by
  have hpq (t) : (p.trans q) t ∈ U := by
    have hh : (p.trans q) t ∈ range (p.trans q) := mem_range_self t
    rw [Path.trans_range] at hh
    rcases hh with ⟨s,he⟩ | ⟨s,he⟩
    · exact he ▸ hp s
    · exact he ▸ hq s
  have hh := actualPath_homotopic_of_in_simplyConnected U
    (a:=⟨u,hu⟩) (b:=⟨z,hz⟩) (p.trans q) r hpq hr
  have hclass := Path.Homotopic.Quotient.eq.mpr hh
  rw [Path.Homotopic.Quotient.mk_trans] at hclass
  exact actualPathClass_overlap_translate a _ _ _ hclass

end EMClassification

#print axioms EMClassification.actualPath_homotopic_of_in_simplyConnected
#print axioms EMClassification.actualPathClass_overlap_translate
#print axioms EMClassification.actualPathClass_overlap_from_paths
