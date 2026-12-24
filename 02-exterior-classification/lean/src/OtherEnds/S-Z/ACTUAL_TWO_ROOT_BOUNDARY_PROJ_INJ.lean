import TOD6_OTHER_END_ACTUAL_TWO_AXIS_ROOTS_TRUE_BOUNDARY_SIGNS
open Set Function
namespace EMClassification

/-- In one fixed actual product, the two nonnegative constraints
with at least one equality admit at most one boundary point over
each projected label. No transversality between the two constraints
is needed once each has strict pressure in that product's vertical. -/
theorem other_end_actual_two_root_boundary_projection_injective
    {Y : Type*} (U : Set Y) (I : Set ℝ)
    (f g : Y → ℝ → ℝ) (s t : Y → ℝ)
    (hS : ∀ y ∈ U, s y ∈ I ∧ f y (s y) = 0)
    (hT : ∀ y ∈ U, t y ∈ I ∧ g y (t y) = 0)
    (hf : ∀ y ∈ U, StrictMonoOn (f y) I)
    (hg : ∀ y ∈ U, StrictMonoOn (g y) I) :
    InjOn Prod.fst {z : Y × ℝ | z.1 ∈ U ∧ z.2 ∈ I ∧
      0 ≤ f z.1 z.2 ∧ 0 ≤ g z.1 z.2 ∧ (f z.1 z.2 = 0 ∨ g z.1 z.2 = 0)} := by
  rintro ⟨y,a⟩ hy ⟨z,b⟩ hz h
  change y = z at h
  subst z
  obtain ⟨hyU,ha,haF,haG,ha0⟩ := hy
  obtain ⟨_,hb,hbF,hbG,hb0⟩ := hz
  have hs := hS y hyU
  have ht := hT y hyU
  have h := other_end_actual_two_active_axis_roots_read_whole_side
    (f y) (g y) (s y) (t y) I hs.1 ht.1 hs.2 ht.2 (hf y hyU) (hg y hyU)
  have ha' : a = max (s y) (t y) := (h a ha).2.mp ⟨haF,haG,ha0⟩
  have hb' : b = max (s y) (t y) := (h b hb).2.mp ⟨hbF,hbG,hb0⟩
  exact Prod.ext rfl (ha'.trans hb'.symm)

end EMClassification
#print axioms EMClassification.other_end_actual_two_root_boundary_projection_injective