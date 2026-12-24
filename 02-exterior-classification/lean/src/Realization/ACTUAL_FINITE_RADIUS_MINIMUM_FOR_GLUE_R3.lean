import TOD2_REALIZATION_ACTUAL_NO_RETURN_FORCES_REAL_CAUSAL_CONFINEMENT_R2

/-! A finite, continuously positive exterior radius agrees with
each original small end radius on that end's own collar.
The constant 1 is inserted before taking the minimum, so the
statement also makes sense for the empty family. -/
namespace EMClassification.ConverseGlue
open Set Function
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {I X:Type*} [TopologicalSpace X]

def actualFiniteClampedRadius (f:I→X→ℝ) : List I→X→ℝ
  | [],_=>1
  | i::L,x=>min (f i x) (actualFiniteClampedRadius f L x)

theorem actual_finite_clamped_radius_is_continuous_and_positive
    (f:I→X→ℝ) (C:∀i,Continuous (f i)) (F:∀i x,0<f i x) (L:List I) :
    Continuous (actualFiniteClampedRadius f L) ∧ ∀x,0<actualFiniteClampedRadius f L x := by
  induction L with
  | nil =>
    exact ⟨continuous_const,fun _=>zero_lt_one⟩
  | cons i L ih =>
    exact ⟨(C i).min ih.1,fun x=>lt_min (F i x) (ih.2 x)⟩

omit [TopologicalSpace X] in
theorem actual_finite_clamped_radius_reads_same_smallest_native_child
    (f:I→X→ℝ) (L:List I) (x:X) (i:I) (H:i∈L)
    (C:f i x≤1) (F:∀j∈L,f i x≤f j x) :
    actualFiniteClampedRadius f L x=f i x := by
  have Lo (L:List I) (H:∀j∈L,f i x≤f j x) :
      f i x≤actualFiniteClampedRadius f L x := by
    induction L with
    | nil => exact C
    | cons q L ih =>
      exact le_min (H q List.mem_cons_self) (ih (fun j h=>H j (List.mem_cons_of_mem _ h)))
  have Hi (L:List I) (H:i∈L) : actualFiniteClampedRadius f L x≤f i x := by
    induction L with
    | nil => exact False.elim (List.not_mem_nil H)
    | cons j L ih =>
      rcases List.mem_cons.mp H with E|Q
      · subst j
        exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih Q)
  exact le_antisymm (Hi L H) (Lo L F)

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_finite_clamped_radius_is_continuous_and_positive
#print axioms EMClassification.ConverseGlue.actual_finite_clamped_radius_reads_same_smallest_native_child
