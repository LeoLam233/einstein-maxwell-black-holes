import TOD4_GRAPH_FACE_ACTUAL_RINDLER_RADIAL_ORIENTATION_R2

/-! The regraph over the regular radial coordinate covers one
common interval at every angular label, beginning at the true
face, with no lower-radius loss in either direction. -/
namespace EMClassification.Tod4
open Set Filter Function Metric
open scoped Topology
noncomputable section

theorem actualGraph_face_coverage_and_radial_inverse_in_one_fixed_inner_interval
    {A : Type*} (f : A→ℝ→ℝ) (h C : ℝ) (H : 0<h) (_C₁ : 1≤C)
    (fzero : ∀ y,f y 0=0)
    (fC : ∀ y,ContinuousOn (f y) (Ico 0 h))
    (_fD : ∀ y r,r∈Ioo 0 h→DifferentiableAt ℝ (f y) r)
    (fP : ∀ y r,r∈Ioo 0 h→0<deriv (f y) r)
    (price : ∀ y r,r∈Ioo 0 h → r ≤ f y r ∧ f y r ≤ C*r) :
    ∀ y x,x∈Ioo (0:ℝ) (h/2) → ∃! r : ℝ,
      r∈Ioo (0:ℝ) h ∧ f y r=x ∧ r≤x ∧ x≤C*r := by
  intro y x X
  have hhalf : h/2∈Ioo (0:ℝ) h := ⟨by linarith only [H],by linarith only [H]⟩
  have inc : Icc (0:ℝ) (h/2)⊆Ico 0 h := fun _ u=>⟨u.1,u.2.trans_lt hhalf.2⟩
  have her : x∈Icc (f y 0) (f y (h/2)) := by
    rw [fzero]
    exact ⟨X.1.le,X.2.le.trans (price y _ hhalf).1⟩
  obtain ⟨r,R,rx⟩ := intermediate_value_Icc hhalf.1.le ((fC y).mono inc) her
  have p : 0<r := by
    by_contra! N
    have z := le_antisymm N R.1
    rw [z,fzero] at rx
    exact X.1.ne rx
  have rH : r∈Ioo 0 h := ⟨p,R.2.trans_lt hhalf.2⟩
  have M : StrictMonoOn (f y) (Ioo 0 h) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) ((fC y).mono (fun _ p=>⟨p.1.le,p.2⟩))
    intro z Z
    exact fP y z (interior_subset Z)
  refine ⟨r,⟨rH,rx,?_⟩,?_⟩
  · rw [←rx]
    exact price y r rH
  · intro q Q
    exact M.injOn Q.1 rH (Q.2.1.trans rx.symm)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_face_coverage_and_radial_inverse_in_one_fixed_inner_interval
