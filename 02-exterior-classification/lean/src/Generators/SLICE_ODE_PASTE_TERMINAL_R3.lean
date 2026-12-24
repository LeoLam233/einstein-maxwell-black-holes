import TOD6_HORIZON_GENERATOR_SLICE_ODE_TERMINAL_LEFT_DERIVATIVE_R3

open Set Filter
open scoped Topology
namespace EMClassification

/-- Restart an actual constrained trajectory at its finite limiting
    point, retaining precisely the derivative determined by the same
    vector field at the junction. -/
theorem horizon_slice_ode_paste_at_terminal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : ℝ → E) {a b : ℝ} (hab : a < b) (v : E)
    (hfg : f b = g b)
    (hf : HasDerivWithinAt f v (Ioo a b) b)
    (hg : HasDerivAt g v b) :
    HasDerivAt (fun t => if t < b then f t else g t) v b := by
  let Y := fun t => if t < b then f t else g t
  have hy : Y b = g b := by simp [Y]
  have h1 : HasDerivWithinAt Y v (Ioo a b) b :=
    hf.congr (fun x hx => by simp [Y,hx.2]) (hy.trans hfg.symm)
  have h2 : HasDerivWithinAt Y v (Ici b) b :=
    hg.hasDerivWithinAt.congr (fun x hx => by simp [Y,not_lt_of_ge (show b ≤ x from hx)]) hy
  have hEq : Ioo a b ∪ Ici b = Ioi a := by
    ext x
    constructor
    · intro hx
      rcases hx with hx|hx
      · exact hx.1
      · exact hab.trans_le hx
    · intro hx
      rcases lt_or_ge x b with hlt|hge
      · exact Or.inl ⟨hx,hlt⟩
      · exact Or.inr hge
  have hBoth := h1.union h2
  rw [hEq] at hBoth
  exact hBoth.hasDerivAt (Ioi_mem_nhds hab)

end EMClassification
#print axioms EMClassification.horizon_slice_ode_paste_at_terminal