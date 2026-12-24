import TOD6_HORIZON_COMPACT_POSITIVE_ORBIT_TAIL_R2

open Set Filter Function
open scoped Topology
namespace EMClassification

/-- A one-sided orbit of the actual normalized ODE needs only its common
local evolution maps to make the compact tail limit invariant. This
handles arbitrary time translates with the same true state, even if the
global phase flow is not yet defined outside the compact limit. -/
theorem horizon_one_sided_actual_curve_tail_invariant
    {Y : Type*} [TopologicalSpace Y]
    (c : ℝ → Y) (P : Y → Y) (hP : Continuous P)
    (s a₀ : ℝ) (hShift : ∀ t ≥ a₀, P (c t) = c (t+s)) :
    MapsTo P (⋂ a : ℝ, closure (c '' Ici a)) (⋂ a : ℝ, closure (c '' Ici a)) := by
  intro y hy
  apply mem_iInter.mpr
  intro a
  have hy' := mem_iInter.mp hy (max a₀ (a-s))
  apply closure_minimal ?_ (isClosed_closure.preimage hP) hy'
  rintro _ ⟨t,ht,rfl⟩
  have ht' := mem_Ici.mp ht
  rw [mem_preimage,hShift t ((le_max_left _ _).trans ht')]
  exact subset_closure ⟨t+s,
    mem_Ici.mpr (sub_le_iff_le_add.mp ((le_max_right _ _).trans ht')),rfl⟩

end EMClassification
#print axioms EMClassification.horizon_one_sided_actual_curve_tail_invariant