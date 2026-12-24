import TOD6_HORIZON_GENERATOR_ACTUAL_SLICE_ODE_UNIQUE_COMMON_INTERVAL

open Set Filter Function
open scoped Topology
namespace EMClassification

/-- Glue the compatible open-time pieces of the same continuing orbit.
    Differentiability of the glued curve is checked on a genuinely open
    piece around each time, not by differentiating a supremum. -/
theorem horizon_actual_slice_ode_glue_open_time_pieces
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (S : Set E) (T : Set ℝ) {a B : ℝ}
    (hCover : ∀ t ∈ Ioo a B, ∃ b ∈ T, t < b)
    (F : ℝ → ℝ → E)
    (hIn : ∀ b ∈ T, MapsTo (F b) (Ioo a b) S)
    (hD : ∀ b ∈ T, ∀ t ∈ Ioo a b, HasDerivAt (F b) (V (F b t)) t)
    (hEq : ∀ b ∈ T, ∀ c ∈ T, EqOn (F b) (F c) (Ioo a b ∩ Ioo a c)) :
    ∃ f : ℝ → E, MapsTo f (Ioo a B) S ∧
      (∀ t ∈ Ioo a B, HasDerivAt f (V (f t)) t) ∧
      ∀ b ∈ T, EqOn f (F b) (Ioo a B ∩ Ioo a b) := by
  classical
  let Z := Ioo a B
  choose R hRT hR using hCover
  let f : ℝ → E := fun t => if ht : t ∈ Z then F (R t ht) t else 0
  have hAg (b : ℝ) (hb : b ∈ T) : EqOn f (F b) (Z ∩ Ioo a b) := by
    intro t ht
    have ht' := ht.1
    rw [show f t = F (R t ht') t from by simp [f,ht']]
    exact hEq (R t ht') (hRT t ht') b hb ⟨⟨ht'.1,hR t ht'⟩,ht.2⟩
  refine ⟨f,?_,?_,hAg⟩
  · intro t ht
    rw [show f t = F (R t ht) t from by simp [f,(show t ∈ Z from ht)]]
    exact hIn (R t ht) (hRT t ht) ⟨ht.1,hR t ht⟩
  · intro t ht
    let b := R t ht
    have hb : b ∈ T := hRT t ht
    have ht' : t ∈ Ioo a b := ⟨ht.1,hR t ht⟩
    rw [hAg b hb ⟨ht,ht'⟩]
    apply (hD b hb t ht').congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioo.inter isOpen_Ioo).mem_nhds
        (show t ∈ Z ∩ Ioo a b from ⟨ht,ht'⟩)] with s hs
    exact hAg b hb hs

end EMClassification
#print axioms EMClassification.horizon_actual_slice_ode_glue_open_time_pieces